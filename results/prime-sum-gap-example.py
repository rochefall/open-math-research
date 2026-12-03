"""Check explicit divisors for 171 consecutive even-indexed prime sums."""

from itertools import accumulate, islice
from math import isqrt

FIRST = 862_372
LAST = 862_542

# Entry j is a proper divisor of the sum of the first 2*(FIRST+j) primes.
DIVISORS = (
    5, 157, 5, 5, 7, 107, 19, 3847, 5, 113, 3, 11,
    5, 3, 3, 3, 5, 5, 139, 3, 19, 3, 13, 3,
    3, 3, 5, 3, 3, 5, 5, 3, 3, 5, 17, 3,
    3, 3, 173, 30559, 3, 3, 3, 3, 3, 83, 8179, 13,
    3607, 5, 71, 31, 131, 3, 73, 4909, 1481, 5, 3, 3,
    3, 3, 3, 11, 3, 11, 3, 5, 3, 3, 173, 17,
    3, 3, 3, 71, 31, 3, 3, 109, 3, 3, 739, 13,
    3, 1303, 5, 5, 5, 6709, 5, 7, 23, 3, 5, 139,
    19, 23, 13, 3, 113, 3, 3, 3, 3, 3, 3, 1619,
    5, 257, 3, 7, 3347, 19, 29, 5, 317, 5, 5, 3,
    3, 5, 17, 3, 43, 7, 17, 3, 3, 3, 5, 3,
    3, 3, 3, 7, 7, 7, 367, 157, 3, 3, 19, 103,
    5, 23, 613, 5, 67, 3, 127, 7, 103, 5, 5, 3,
    23333, 5, 13, 3, 3, 3, 3, 3, 3, 3, 19, 97,
    11, 31, 5,
)


def verify():
    # The sieve bound is checked by requiring exactly the requested number
    # of partial sums to be present, so it need not be a theorem about p_n.
    limit = 35_000_000
    prime = bytearray(b"\1") * (limit + 1)
    prime[0:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p)//p + 1)

    first_primes = islice((p for p in range(2, limit + 1) if prime[p]), 2*LAST)
    even_sums = islice(accumulate(first_primes), 1, None, 2)
    sums = list(islice(even_sums, FIRST - 1, LAST))
    if len(sums) != len(DIVISORS) or len(sums) != LAST - FIRST + 1:
        raise ValueError("Incomplete range or divisor list")
    for n, (value, divisor) in enumerate(zip(sums, DIVISORS), FIRST):
        if not 1 < divisor < value or value % divisor:
            raise ValueError(f"Invalid divisor at n={n}")
    print(f"Verified {len(sums)} composite sums, from n={FIRST} through n={LAST}.")
    print(f"Endpoint sums {sums[0]} and {sums[-1]}.")


if __name__ == "__main__":
    verify()
