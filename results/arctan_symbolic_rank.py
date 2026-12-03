"""Rank of formal arctangent cubes after exact Gaussian-prime angle decompositions.

A full rank rules out identities established by expanding the Gaussian-prime
angle decompositions as formal polynomials. It does not assert algebraic
independence of the actual real angles.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt, prod
import sys


def atan_bounds(t: Fraction) -> tuple[Fraction, Fraction]:
    """Rational bounds from adjacent sums of the alternating Taylor series."""
    assert -Fraction(1, 2) <= t <= Fraction(1, 2)
    value = abs(t)
    term = value
    total = Fraction(0)
    for k in range(12):
        total += (-1) ** k * term / (2 * k + 1)
        term *= value * value
    lower, upper = total, total + term / 25
    return (lower, upper) if t >= 0 else (-upper, -lower)


five_lo, five_hi = atan_bounds(Fraction(1, 5))
two39_lo, two39_hi = atan_bounds(Fraction(1, 239))
# Machin's identity gives pi/4 = 4 atan(1/5) - atan(1/239).
PI4 = (4 * five_lo - two39_hi, 4 * five_hi - two39_lo)


def primes_up_to(bound: int) -> list[int]:
    flags = bytearray(b'\1') * (bound + 1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            count = (bound - p * p) // p + 1
            flags[p * p :: p] = b'\0' * count
    return [p for p in range(2, bound + 1) if flags[p]]


@cache
def sqrt_minus_one(p: int) -> int:
    nonresidue = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
    root = pow(nonresidue, (p - 1) // 4, p)
    assert (root * root + 1) % p == 0
    return root


@cache
def gaussian_prime(p: int) -> tuple[int, int]:
    previous, current = p, min(sqrt_minus_one(p), p - sqrt_minus_one(p))
    while current * current > p:
        previous, current = current, previous % current
    other = isqrt(p - current * current)
    assert current * current + other * other == p
    return (max(current, other), min(current, other))


def norm_factorizations(bound: int) -> list[dict[int, int]]:
    factors = [{} for _ in range(bound + 1)]
    remaining = [n * n + 1 for n in range(bound + 1)]
    for n in range(1, bound + 1, 2):
        remaining[n] //= 2
    for p in primes_up_to(bound):
        if p % 4 != 1:
            continue
        root = sqrt_minus_one(p)
        for start in (root, p - root):
            for n in range(start, bound + 1, p):
                exponent = 0
                while remaining[n] % p == 0:
                    remaining[n] //= p
                    exponent += 1
                factors[n][p] = exponent
    for n in range(1, bound + 1):
        if remaining[n] != 1:
            # All prime factors <= bound were removed. A product of two
            # remaining factors is larger than n^2 + 1.
            assert remaining[n] > bound and remaining[n] % 4 == 1
            factors[n][remaining[n]] = 1
    return factors


@cache
def prime_angle_bounds(p: int) -> tuple[Fraction, Fraction]:
    x, y = gaussian_prime(p)
    ratio = Fraction(y, x)
    if ratio <= Fraction(1, 2):
        return atan_bounds(ratio)
    lo, hi = atan_bounds((ratio - 1) / (ratio + 1))
    return (PI4[0] + lo, PI4[1] + hi)


def multiply_bounds(m: int, bounds: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    a, b = m * bounds[0], m * bounds[1]
    return min(a, b), max(a, b)


def angle_coordinates(n: int, norm_factors: dict[int, int]) -> dict[int, int]:
    """Give coordinates of atan(n), using 0 for pi/4 and p for atan(y_p/x_p)."""
    real, imaginary = 1, n
    odd = n % 2
    if odd:
        real, imaginary = (1 + n) // 2, (n - 1) // 2
    powers = {}
    lo, hi = multiply_bounds(odd, PI4)
    for p, exponent in norm_factors.items():
        x, y = gaussian_prime(p)
        signed_exponent = 0
        for _ in range(exponent):
            for sign in (1, -1):
                new_real = real * x + imaginary * sign * y
                new_imaginary = imaginary * x - real * sign * y
                if new_real % p == 0 and new_imaginary % p == 0:
                    real, imaginary = new_real // p, new_imaginary // p
                    signed_exponent += sign
                    break
            else:
                raise AssertionError(f'Gaussian division failed for n={n}, p={p}')
        if signed_exponent:
            powers[p] = signed_exponent
            lower, upper = multiply_bounds(signed_exponent, prime_angle_bounds(p))
            lo, hi = lo + lower, hi + upper

    units = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    turns = units.index((real, imaginary))
    lower, upper = multiply_bounds(2 * turns, PI4)
    lo, hi = lo + lower, hi + upper
    cycles = (lo + hi) // (8 * (PI4[0] + PI4[1]))
    for rotation in range(cycles - 1, cycles + 2):
        lower, upper = multiply_bounds(-8 * rotation, PI4)
        if 0 < lo + lower and hi + upper < 2 * PI4[0]:
            coefficient = odd + 2 * turns - 8 * rotation
            if coefficient:
                powers[0] = coefficient
            return powers
    raise AssertionError(f'Could not certify the principal angle for n={n}')


def power_row(powers: dict[int, int], degree: int) -> dict[tuple[int, ...], int]:
    # The multinomial coefficient can be omitted since it is the same in each row.
    return {key: prod(powers[p] for p in key)
            for key in combinations_with_replacement(sorted(powers), degree)}


def modular_rank(rows: list[dict[tuple[int, ...], int]], prime: int) -> int:
    pivots = {}
    for values in rows:
        row = {key: value % prime for key, value in values.items() if value % prime}
        while row:
            key = max(row)
            if key not in pivots:
                inverse = pow(row[key], -1, prime)
                pivots[key] = {monomial: value * inverse % prime for monomial, value in row.items()}
                break
            factor = row[key]
            for monomial, value in pivots[key].items():
                difference = (row.get(monomial, 0) - factor * value) % prime
                if difference:
                    row[monomial] = difference
                else:
                    row.pop(monomial, None)
    return len(pivots)


def main() -> None:
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    assert bound >= 7
    norm_factors = norm_factorizations(bound)
    coordinates = [angle_coordinates(n, norm_factors[n]) for n in range(1, bound + 1)]
    # Positive control from the original MathOverflow question.
    control = Counter()
    for n, coefficient in ((1, 15), (2, -10), (3, -2), (7, 3)):
        for monomial, value in power_row(coordinates[n - 1], 2).items():
            control[monomial] += coefficient * value
    assert not any(control.values())
    prime = 65521
    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    rank = modular_rank([power_row(p, 3) for p in coordinates], prime)
    print(f'Positive control passed. Cubic coefficient rank modulo {prime}: {rank} / {bound}.')


if __name__ == '__main__':
    main()
