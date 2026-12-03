"""Exclude multiplier 2 for an even Giuga number with a given factor count."""

from argparse import ArgumentParser
from bisect import bisect_right
from itertools import accumulate
from math import isqrt

SCALE = 10**12
MODULUS_PREFIX = 20


def primes_through(limit):
    prime = bytearray(b'\x01') * (limit + 1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            start = p*p
            prime[start:limit+1:p] = bytes((limit-start)//p + 1)
    return [p for p, marked in enumerate(prime) if marked]


def exclude_count(count, primes, limit):
    rounded = [0, *accumulate((SCALE + p - 1)//p for p in primes)]
    if len(primes) < count or rounded[count] >= 3*SCALE:
        raise ValueError('Could not certify that the reciprocal sum is less than 3')
    last_checks = 0
    branches = 0
    crt_prunes = 0
    nprimes = len(primes)

    def visit(start, remaining, product, deficit, modulus):
        nonlocal last_checks, branches, crt_prunes
        branches += 1
        if remaining == 1:
            last_checks += 1
            q, residue = divmod(product-1, deficit)
            if residue == 0 and q > primes[start-1]:
                raise RuntimeError(f'Unresolved forced last factor {q} for prefix product {product}')
            return

        first = bisect_right(primes, product//deficit, lo=start)
        last_possible = (remaining*product-1)//deficit
        if remaining == 2:
            least = max(primes[start-1]+1, product//deficit+1)
            if least > last_possible:
                return
            # The two remaining primes have product congruent to this residue.
            # Bound the product using the lower and upper bounds for the first.
            residue = -pow(deficit % modulus, -1, modulus) % modulus
            if residue*(deficit*least-product) > product*last_possible**2:
                crt_prunes += 1
                return
        scaled_deficit = deficit*SCALE
        for i in range(first, nprimes):
            p = primes[i]
            if p > last_possible:
                return
            if i + remaining <= nprimes:
                optimistic = rounded[i+remaining] - rounded[i]
                if scaled_deficit >= product*optimistic:
                    return
            new_modulus = modulus*p if count-remaining < MODULUS_PREFIX else modulus
            visit(i+1, remaining-1, product*p, deficit*p-product, new_modulus)
        if last_possible > limit:
            raise RuntimeError(f'Sieve cap reached: next prime could be as large as {last_possible}')

    # Force 2. The numerator of 2 - 1/2 is 3 over denominator 2.
    visit(1, count-1, 2, 3, 2)
    return branches, last_checks, crt_prunes


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int, nargs='?', default=60)
    parser.add_argument('last', type=int, nargs='?', default=60)
    parser.add_argument('--sieve-limit', type=int, default=1_000_000)
    args = parser.parse_args()
    if args.first < 3 or args.last < args.first or args.sieve_limit < 3:
        parser.error('require 3 <= first <= last and a sieve limit of at least 3')
    primes = primes_through(args.sieve_limit)
    for count in range(args.first, args.last+1):
        branches, last_checks, crt_prunes = exclude_count(count, primes, args.sieve_limit)
        print(f'{count}: {branches} prefixes, {last_checks} last-factor checks, '
              f'{crt_prunes} two-factor CRT exclusions', flush=True)


if __name__ == '__main__':
    main()
