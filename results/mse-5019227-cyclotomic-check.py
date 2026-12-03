from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial


@cache
def cyclotomic(order):
    def exact_quotient(numerator, denominator):
        degree = len(denominator) - 1
        quotient = [0] * (len(numerator) - degree)
        for k in range(len(quotient) - 1, -1, -1):
            q = quotient[k] = numerator[k + degree]
            for j, factor in enumerate(denominator):
                numerator[k + j] -= q * factor
        assert not any(numerator)
        return quotient

    polynomial = [-1] + [0] * (order - 1) + [1]
    for d in range(1, order):
        if order % d == 0:
            polynomial = exact_quotient(polynomial, cyclotomic(d))
    return polynomial


def split_sign_products(n):
    modulus = cyclotomic(2 * n)
    dimension = len(modulus) - 1
    one = [1] + [0] * (dimension - 1)

    def reduce(poly):
        for k in range(len(poly) - 1, dimension - 1, -1):
            q = poly[k]
            for j in range(dimension):
                poly[k - dimension + j] -= q * modulus[j]
        return poly[:dimension] + [0] * max(0, dimension - len(poly))

    def mul(x, y):
        polynomial = [0] * (2 * dimension - 1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    polynomial[i + j] += a * b
        return reduce(polynomial)

    powers = [reduce([0] * k + [1]) for k in range(1, n + 1)]
    cutoff = min(2 * n, 2 ** (n - 1))
    plus, minus = [one], [one]
    for signs in product((1, -1), repeat=n):
        root = [sum(sign * y[j] for sign, y in zip(signs, powers))
                for j in range(dimension)]
        coefficients = minus if signs.count(-1) % 2 else plus
        if len(coefficients) <= cutoff:
            coefficients.append([0] * dimension)
        for k in range(len(coefficients) - 1, 0, -1):
            coefficients[k] = [a - b for a, b in zip(coefficients[k],
                                                       mul(coefficients[k - 1], root))]
    return plus, minus


def bernoulli(k):
    values = [Fraction(1)]
    for n in range(1, k + 1):
        values.append(-sum(comb(n + 1, i) * values[i] for i in range(n)) / (n + 1))
    return values[-1]


def valuation(n):
    return (n & -n).bit_length() - 1


for n in range(1, 16):
    plus, minus = split_sign_products(n)
    average_twice = [[a + b for a, b in zip(u, v)] for u, v in zip(plus, minus)]
    assert all(not any(coefficient) for coefficient in average_twice[1:2 * n])
    if n >= 4:
        expected = ((-1)**(n+1) * 2**(2*n-3) * factorial(n-1)**2
                    - 2**(3*n-3) * (2**(2*n)-1) * bernoulli(2*n)/n)
        assert expected.denominator == 1 and expected
        assert average_twice[2*n] == [2 * expected] + [0] * (len(average_twice[0])-1)
        assert valuation(abs(expected.numerator)) == 3*n-4-valuation(n)
        print(n, expected, valuation(abs(expected.numerator)), flush=True)
    else:
        assert len(average_twice) <= 2 * n
        print(n, 'zero polynomial', flush=True)
