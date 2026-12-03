"""Reproduce the finite checks for A386251 and compute the transition table.

Run with Python 3.9 or later. The Lean proof checks the dimension-5154
counterexample independently of this search.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, islice, permutations, product
from math import gcd, isqrt


BASE = ((2, -1, -1), (-1, 2, -1), (-1, -1, 2))


def triangle(n: int, lengths: tuple[int, int, int]):
    budget = tuple(side * side - n for side in lengths)
    surplus = sum(budget) - 3 * n
    if min(budget) < 0 or surplus < 0:
        return None

    types = []
    for a, b in product(range(1, isqrt(budget[0] + 1) + 1),
                        range(1, isqrt(budget[1] + 1) + 1)):
        for row in ((a, b, -a - b), (a, -b, b - a)):
            if not row[2]:
                continue
            cost = tuple(value * value - 1 for value in row)
            extra = sum(cost) - 3
            if 0 < extra <= surplus and all(value <= cap for value, cap in zip(cost, budget)):
                types.append((extra, cost, row))
    types.sort()
    chosen = []

    def search(start, extra, remaining):
        if extra == 0:
            if any(cost % 3 for cost in remaining):
                return None
            counts = [cost // 3 for cost in remaining]
            rows = chosen + [row for row, count in zip(BASE, counts) for _ in range(count)]
            if len(rows) != n:
                return None
            columns = tuple(tuple(column) for column in zip(*rows))
            if any(gcd(*column) != 1 for column in columns):
                return None
            shapes = [Counter(map(abs, column)) for column in columns]
            if len({tuple(sorted(shape.items())) for shape in shapes}) != 3:
                return None
            return columns

        if len(chosen) == n:
            return None
        for index in range(start, len(types)):
            used, costs, row = types[index]
            if used > extra:
                break
            updated = tuple(left - cost for left, cost in zip(remaining, costs))
            if min(updated) < 0:
                continue
            chosen.append(row)
            answer = search(index, extra - used, updated)
            chosen.pop()
            if answer is not None:
                return answer
        return None

    return search(0, surplus, budget)


def diagonal_shapes(n: int, length: int):
    """Enumerate the primitive absolute-coordinate multisets of one length."""
    initial = length * length - n
    if initial < 0:
        return
    values = []

    def fill(minimum, extra):
        if not extra:
            ones = n - len(values)
            if ones > 0 or gcd(*values) == 1:
                yield (1,) * ones + tuple(values)
        elif len(values) < n:
            for value in range(minimum, isqrt(extra + 1) + 1):
                values.append(value)
                yield from fill(value, extra - value * value + 1)
                values.pop()

    yield from fill(2, initial)


def four_edge_lower_bound(n: int) -> int:
    """Lower bound obtained by requiring four mutually noncongruent diagonals."""
    count = 0
    total = 0
    length = isqrt(n - 1) + 1
    while True:
        for _ in diagonal_shapes(n, length):
            total += length
            count += 1
            if count == 4:
                return total + total % 2
        length += 1



def four_segment_bound(n: int) -> int:
    """Lower bound for closed walks with four or more admissible steps."""
    bound = four_edge_lower_bound(n)
    minimum = isqrt(n - 1) + 1
    if bound != 4 * minimum:
        return bound

    minimum_shapes = list(islice(diagonal_shapes(n, minimum), 5))
    if len(minimum_shapes) != 4:
        return bound

    if not can_balance_even_counts(minimum_shapes):
        return bound + 2
    return bound


def can_balance_even_counts(shapes):
    # Every coordinate of a four-step closed walk has an even number of
    # even entries. One column cannot have more evens than all the others
    # can match, and there must be an even total number of evens.
    even_counts = [sum(value % 2 == 0 for value in shape) for shape in shapes]
    total = sum(even_counts)
    return total % 2 == 0 and 2 * max(even_counts) <= total


def small_deficit_candidates():
    """The deficits below 44 for which four shortest shapes pass parity."""
    # At most 14 coordinates exceed one, so the dimension used to enumerate
    # the shapes here does not exclude any possibilities.
    m = 8
    return tuple(
        deficit for deficit in range(44)
        if any(can_balance_even_counts(shapes)
               for shapes in combinations(diagonal_shapes(m*m - deficit, m), 4))
    )


def triangle_witness(n: int, limit: int):
    minimum = isqrt(n - 1) + 1
    candidates = []
    for total in range(limit, 3 * minimum - 1, -2):
        for a in range(minimum, total // 3 + 1):
            for b in range(a, (total - a) // 2 + 1):
                c = total - a - b
                excess = a*a + b*b + c*c - 6*n
                if a + b > c and excess >= 0:
                    candidates.append((excess, a, b, c))

    # Smaller excesses require fewer exceptional coordinate rows.
    for _, a, b, c in sorted(candidates):
        lengths = (a, b, c)
        steps = triangle(n, lengths)
        if steps is not None:
            return lengths, steps
    return None


def verify_triangle(n, limit, lengths, steps):
    assert len(steps) == 3 and sum(lengths) <= limit
    assert all(len(step) == n and all(step) and gcd(*step) == 1 for step in steps)
    assert all(sum(x*x for x in step) == length*length
               for step, length in zip(steps, lengths))
    assert all(sum(row) == 0 for row in zip(*steps))
    assert len({tuple(sorted(map(abs, step))) for step in steps}) == 3


@lru_cache(maxsize=1)
def exceptional_states():
    """Reachable states by excess, with residues and differences in shape."""
    limit = 120
    largest_entry = isqrt(limit + 6)
    tracked_entries = range(3, largest_entry + 1)
    zero_profile = (0,) * len(tracked_entries)
    rows = set()
    for a in range(1, largest_entry + 1):
        for b in range(a, largest_entry + 1):
            magnitudes = (a, b, a + b)
            excess = sum(x*x for x in magnitudes) - 6
            if not 0 < excess <= limit:
                continue
            for row in permutations(magnitudes):
                residues = tuple((x*x - 1) % 3 for x in row)
                profile = tuple(int(row[0] == x) - int(row[1] == x)
                                for x in tracked_entries)
                rows.add((excess, residues, profile))

    reachable = [set() for _ in range(limit + 1)]
    reachable[0].add(((0, 0, 0), zero_profile))
    for excess in range(1, limit + 1):
        for cost, added_residues, added_profile in rows:
            if cost > excess:
                continue
            for residues, profile in reachable[excess - cost]:
                new_residues = tuple((a+b) % 3 for a, b in zip(residues, added_residues))
                new_profile = tuple(a+b for a, b in zip(profile, added_profile))
                reachable[excess].add((new_residues, new_profile))
    return reachable, zero_profile


def transition_table(equal_sides=False):
    """Minimum excess for total 4m, or 4m-2 with equal short sides."""
    reachable, zero_profile = exceptional_states()
    table = []
    for m in range(9):
        thresholds = []
        for deficit in range(3):
            if equal_sides:
                target = (deficit, deficit, (deficit - 8*m + 4) % 3)
                first_excess = (6*deficit - 8*m + 4) % 18
            else:
                target = (deficit, (deficit + 2*m + 1) % 3, (deficit - 4*m + 1) % 3)
                first_excess = (6*deficit - 2*m + 2) % 18
            for excess in range(first_excess, len(reachable), 18):
                if any(residues == target and (not equal_sides or profile != zero_profile)
                       for residues, profile in reachable[excess]):
                    thresholds.append(excess)
                    break
            else:
                raise RuntimeError(f"No threshold for residues {(m, deficit)}")
        table.append(tuple(thresholds))
    return tuple(table)


if __name__ == '__main__':
    for dimension in range(6, 5154):
        lower_bound = four_segment_bound(dimension)
        witness = triangle_witness(dimension, lower_bound)
        if witness is None:
            raise RuntimeError(f"No triangle witness found in dimension {dimension}")
        verify_triangle(dimension, lower_bound, *witness)
    print("Verified a three-segment minimizer in every dimension 6 through 5153.")
    if triangle_witness(5154, 288) is not None:
        raise RuntimeError("Unexpected triangle in dimension 5154")
    print("Excluded all three-segment walks of length at most 288 in dimension 5154.")

    print("Thresholds by m modulo 9 and deficit modulo 3")
    for residue, thresholds in enumerate(transition_table()):
        print(residue, *thresholds)
    print("Deficits below 44 permitting four equal shortest steps:", *small_deficit_candidates())

    print("Thresholds for triangles of length 4m-2")
    for residue, thresholds in enumerate(transition_table(equal_sides=True)):
        print(residue, *thresholds)
