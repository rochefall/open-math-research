"""Check the finite exceptions for the near-middle band of Erdős 699."""

from math import comb, gcd

# Theorem 4 of Laishram, Nair and Shorey, with pairs (first term, length).
EXCEPTIONS = (
    (5, 2), (7, 2), (25, 2), (33, 2), (75, 2), (243, 2), (11, 3), (117, 3),
    (9, 4), (15, 4), (19, 4), (21, 4), (115, 4), (13, 5), (19, 5), (17, 6),
    (15, 7), (21, 8), (37, 8), (19, 9), (41, 9), (87, 19), (89, 19), (81, 23),
)


def ten_times_multiplier(k):
    if k <= 38:
        return 60
    if 76 <= k <= 149 or 152 <= k <= 155:
        return 47
    return 50


def largest_prime_factor(n):
    largest = 1
    factor = 2
    while factor*factor <= n:
        while n % factor == 0:
            largest = factor
            n //= factor
        factor += 1
    return max(largest, n)


def exception_triples():
    for first, length in EXCEPTIONS:
        for offset_parity in (0, 1):
            last_offset = 2*(length-1) + offset_parity
            n = first + last_offset
            for i in (last_offset+1, last_offset+2):
                if i < 4:
                    continue
                for j in range(i+1, n//2+1):
                    if 10*(i+n-2*j-1) <= ten_times_multiplier(length)*length:
                        yield n, i, j


def main():
    triples = sorted(set(exception_triples()))
    strict_exceptions = []
    for n, i, j in triples:
        witness = largest_prime_factor(gcd(comb(n, i), comb(n, j)))
        if witness < i:
            raise SystemExit(f'Counterexample at {(n, i, j)}: maximal prime {witness}')
        if witness == i:
            strict_exceptions.append((n, i, j))
    print(f'Checked {len(triples)} triples from {len(EXCEPTIONS)} progression exceptions')
    print(f'Strict-threshold exceptions: {strict_exceptions}')


if __name__ == '__main__':
    main()
