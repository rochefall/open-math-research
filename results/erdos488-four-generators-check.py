"""Exact finite certificate for the four-generator floor-count bound."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import lcm


def overlap_bound(count):
    """Maximum among at most three divisor classes with moduli at least two."""
    masks = [
        sum(1 << (multiple - 1) for multiple in range(modulus, count + 1, modulus))
        for modulus in range(2, count + 2)
    ]
    return max(
        (first | second | third).bit_count()
        for first, second, third in combinations_with_replacement(masks, 3)
    )


def primitive(generators):
    return all(larger % smaller for smaller, larger in combinations(generators, 2))


def gap(generators, cutoff):
    counts = [cutoff // generator for generator in generators]
    points = {
        multiplier * generator
        for generator, count in zip(generators, counts)
        for multiplier in range(1, count + 1)
    }
    return 2 * len(points) - sum(counts)


def verify():
    # The analytic estimate handles the largest generator count s >= 28.
    # For smaller s, failure would force H_3 <= 3 + 2*overlap_bound(s) - s.
    possible = {}
    for count in range(1, 28):
        triple_gap_limit = 3 + 2 * overlap_bound(count) - count
        if 3 * count <= 4 * triple_gap_limit:
            # w <= floor(4*H_3/3), and u <= w + H_3.
            possible[count] = 4 * triple_gap_limit // 3 + triple_gap_limit

    max_count = max(possible.values())
    triples = 0
    quadruples = 0
    minimum = None
    for quotients in combinations(range(2, max_count + 1), 3):
        if not primitive(quotients):
            continue
        triples += 1
        # At a first failure the cutoff x is a common multiple of three
        # generators x/t. The fourth generator z must intersect one of
        # these by x. Then z/x = j/(k*t), with j <= t and k <= floor(x/z).
        ratios = {
            Fraction(j, k * divisor)
            for divisor in quotients
            for j in range(1, divisor + 1)
            for k in range(1, max_count + 1)
        }
        for ratio in ratios:
            fourth_count = ratio.denominator // ratio.numerator
            floor_counts = (*quotients, fourth_count)
            cutoff_bound = possible.get(min(floor_counts), 0)
            if max(floor_counts) > cutoff_bound:
                continue
            cutoff = lcm(*quotients, ratio.denominator)
            generators = tuple(sorted(
                [cutoff // divisor for divisor in quotients]
                + [cutoff * ratio.numerator // ratio.denominator]
            ))
            if not primitive(generators):
                continue
            quadruples += 1
            value = gap(generators, cutoff)
            minimum = value if minimum is None else min(minimum, value)
            if value < 4:
                raise RuntimeError(f"Counterexample at {generators}, cutoff {cutoff}: {value}")

    if minimum is None:
        raise RuntimeError("No candidate quadruples were checked")
    print(f"Cutoff bound by largest-generator floor count: {possible}")
    print(f"Largest floor count at a putative first failure: {max_count}")
    print(f"Primitive quotient triples checked: {triples:,}")
    print(f"Primitive quadruple configurations checked: {quadruples:,}")
    print(f"Minimum gap in the checked quadruple configurations: {minimum}")


if __name__ == "__main__":
    verify()
