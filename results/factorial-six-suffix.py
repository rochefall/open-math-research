"""Verify a lower bound on the number of sixes in decimal factorials."""

from argparse import ArgumentParser
from math import factorial
from sys import get_int_max_str_digits, set_int_max_str_digits

WIDTH = 768


def decimal_suffixes(first, last, width):
    """Yield (k, suffix) for k! with trailing decimal zeros removed."""
    if width < 1 or first < 4*(width + 1) or last < first:
        raise ValueError('require width >= 1, first >= 4*(width + 1), and last >= first')
    modulus = 5**width
    two_power = 2**width
    coefficient = pow(two_power, -1, modulus)
    for k in range(1, last + 1):
        stripped = k
        adjusted = coefficient
        while stripped % 5 == 0:
            stripped //= 5
            if adjusted & 1:
                adjusted += modulus
            adjusted //= 2
        coefficient = adjusted*stripped % modulus
        if k >= first:
            yield k, two_power*coefficient


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int, nargs='?', default=10001)
    parser.add_argument('last', type=int, nargs='?', default=1_000_000)
    args = parser.parse_args()
    if args.first < 0 or args.last < args.first:
        parser.error('require 0 <= first <= last')

    suffix_first = max(args.first, 4*(WIDTH + 1))
    exact_last = min(args.last, suffix_first - 1)
    if exact_last >= args.first:
        digit_limit = get_int_max_str_digits()
        if 0 < digit_limit < 4*exact_last:
            set_int_max_str_digits(4*exact_last)
        value = factorial(args.first)
        for k in range(args.first, exact_last + 1):
            if str(value).count('6') == 24:
                raise SystemExit(f'Found exactly 24 sixes at {k}')
            value *= k + 1
        print(f'Checked {args.first} through {exact_last} by exact factorials')
    if suffix_first > args.last:
        return

    minimum = WIDTH + 1
    for k, suffix in decimal_suffixes(suffix_first, args.last, WIDTH):
        count = str(suffix).count('6')
        if count < minimum:
            minimum = count
            minimum_at = k
        if count <= 24:
            raise SystemExit(f'Suffix test inconclusive at {k}: only {count} sixes')
    print(f'Checked {suffix_first} through {args.last}; minimum {minimum} suffix sixes at {minimum_at}')


if __name__ == '__main__':
    main()
