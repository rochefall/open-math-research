"""Exact finite certificates for the equal-length lattice-walk problem."""

from functools import lru_cache
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, islice, product
from math import gcd, isqrt
from pathlib import Path

# Reuse the shape enumeration and the finite triangle search.
here = Path(__file__).resolve().parent
module_path = here / 'a386251-finite-verification.py'
if not module_path.is_file():
    module_path = here.parent / 'outputs' / module_path.name
spec = spec_from_file_location('lattice_walks', module_path)
walks = module_from_spec(spec)
spec.loader.exec_module(walks)

SMALL_DEFICITS = (30, 33, 36, 38, 39, 41, 42)
BASE_ROWS = (
    ((2, -2, 1, -1), 5),
    ((-2, 4, -1, -1), 1),
    ((2, 1, -2, -1), 2),
    ((-2, -1, -1, 4), 2),
    ((-1, -1, 3, -1), 3),
)


def four_step_construction(n, length):
    """Return four displacements if the balanced row construction fits."""
    deficit = length*length - n
    for b in range(3):
        a, rem = divmod(deficit - 30 - 8*b, 3)
        if a < 0 or rem:
            continue
        padding = n - 13 - a - b
        if padding <= 0:
            continue
        row_counts = BASE_ROWS + (
            ((2,2,-2,-2), a), ((3,3,-3,-3), b), ((1,1,-1,-1), padding)
        )
        return tuple(zip(*(row for row,count in row_counts for _ in range(count))))
    return None


@lru_cache(maxsize=None)
def signed_row(magnitudes):
    """A zero-sum sign choice for a row, if one exists."""
    total = sum(magnitudes)
    if total % 2 or 2*max(magnitudes) > total:
        return None
    first, *rest = magnitudes
    for signs in product((1, -1), repeat=len(rest)):
        row = (first,) + tuple(a*s for a,s in zip(rest, signs))
        if sum(row) == 0:
            return row
    return None


def pack_four_shapes(shapes):
    """Decide whether four shapes fit together, returning a witness."""
    @lru_cache(maxsize=None)
    def search(columns):
        if not columns[0]:
            return ()
        anchor = max(range(4), key=lambda i: columns[i][-1])
        pools = [tuple(sorted(set(col), reverse=True)) for col in columns]
        largest = pools[anchor][0]
        if largest == 1:
            return ((1, 1, -1, -1),) * len(columns[0])
        pools[anchor] = (largest,)
        for magnitudes in product(*pools):
            row = signed_row(magnitudes)
            if row is None:
                continue
            reduced = []
            for column, entry in zip(columns, magnitudes):
                pos = column.index(entry)
                reduced.append(column[:pos] + column[pos+1:])
            tail = search(tuple(reduced))
            if tail is not None:
                return (row,) + tail
        return None

    rows = search(shapes)
    return None if rows is None else tuple(zip(*rows))


def four(n, length):
    steps = four_step_construction(n, length)
    if steps is not None:
        return steps
    deficit = length*length - n
    if n >= 82 and deficit < 44:
        # The small-deficit classification applies when there is ample padding.
        assert deficit not in SMALL_DEFICITS
        return None
    shapes = tuple(walks.diagonal_shapes(n, length))
    for selection in combinations(shapes, 4):
        if walks.can_balance_even_counts(selection):
            witness = pack_four_shapes(selection)
            if witness is not None:
                return witness
    return None


def three(n, length):
    if n <= 4 or length%2 or length*length < 2*n:
        return None
    if len(tuple(islice(walks.diagonal_shapes(n, length), 3))) < 3:
        return None
    return walks.triangle(n, (length,)*3)


def verify_walk(n, length, steps):
    assert all(len(step) == n and all(step) and gcd(*step) == 1 for step in steps)
    assert all(sum(x*x for x in step) == length*length for step in steps)
    assert all(sum(row) == 0 for row in zip(*steps))
    shapes = {tuple(sorted(map(abs, step))) for step in steps}
    assert len(shapes) == len(steps)


def verify_many_steps_bound(n, upper):
    """Exclude any cheaper walk with at least five equal-length steps."""
    m = isqrt(n-1) + 1
    for length in range(m, (upper-1)//5+1):
        minimum_steps = 5 + length%2
        if minimum_steps*length >= upper:
            continue
        enough = len(tuple(islice(walks.diagonal_shapes(n, length), minimum_steps)))
        if enough == minimum_steps:
            raise RuntimeError(f'More than four steps need checking at {(n,length)}')


def finite_minimum(n):
    m = isqrt(n-1)+1
    if n == 3:
        upper = 84
    elif n == 4:
        upper = 52
    elif n < 14:
        upper = 36
    else:
        upper = 4*(m+3)
    for total, step_count, length in sorted(
        (k*l,k,l) for k in (3,4) for l in range(m,upper//k+1)
    ):
        steps = three(n,length) if step_count == 3 else four(n,length)
        if steps is not None:
            verify_walk(n,length,steps)
            verify_many_steps_bound(n,total)
            return total,step_count,length
    raise RuntimeError(f'No admissible triangle or quadrilateral found at {n}')


if __name__ == '__main__':
    import sys
    assert tuple(walks.small_deficit_candidates()) == SMALL_DEFICITS
    last = int(sys.argv[1]) if len(sys.argv) > 1 else 1089
    if last < 3:
        raise SystemExit('Supply a final dimension of at least 3.')
    for dimension in range(3,last+1):
        print(dimension,*finite_minimum(dimension),flush=True)
