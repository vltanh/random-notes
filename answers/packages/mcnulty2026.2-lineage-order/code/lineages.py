"""Exact rational polynomials for a common Kingman branch length.

A polynomial maps a power of q = exp(-t) to a rational coefficient.
A count distribution is indexed by the number of surviving lineages.
"""
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, lcm


def add_polynomial(destination, source, factor=1):
    for degree, coefficient in source.items():
        destination[degree] += factor * coefficient


def add_product(destination, left, right, factor=1):
    for left_degree, left_coefficient in left.items():
        for right_degree, right_coefficient in right.items():
            destination[left_degree + right_degree] += factor * left_coefficient * right_coefficient


def convolve(left, right):
    total = [Counter() for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            add_product(total[i + j], a, b)
    return total


def rate(lineages):
    return lineages * (lineages - 1) // 2


@cache
def transition(initial, final):
    """Return the ordinary Kingman count kernel in the q variable."""
    if not 1 <= final <= initial:
        return {}
    decay = rate(initial)
    if initial == final:
        return {decay: Fraction(1)}

    polynomial = Counter()
    for degree, coefficient in transition(initial - 1, final).items():
        integrated = rate(initial) * coefficient / (decay - degree)
        polynomial[degree] += integrated
        polynomial[decay] -= integrated
    return polynomial


def through_edge(distribution, singleton_survives=False):
    """Transmit a distribution, weighted by tagged survival when requested."""
    result = [Counter() for _ in distribution]
    for initial in range(1, len(distribution)):
        for final in range(1, initial + 1):
            if singleton_survives:
                kernel = transition(initial + 1, final + 1)
                factor = Fraction(final * (final + 1), initial * (initial + 1))
            else:
                kernel = transition(initial, final)
                factor = 1
            add_product(result[final], distribution[initial], kernel, factor)
    return result


def balanced_families(maximum_size):
    """Return ordinary masses F and insertion survival masses H."""
    ordinary = [None, [{}, {0: Fraction(1)}]]
    surviving = [None, [{}, {1: Fraction(1)}]]
    for size in range(2, maximum_size + 1):
        spine, sibling = size // 2, (size + 1) // 2
        ordinary.append(through_edge(convolve(ordinary[spine], ordinary[sibling])))
        surviving.append(through_edge(convolve(surviving[spine], ordinary[sibling]),
                                      singleton_survives=True))
    return ordinary, surviving


def tail_gain(ordinary, surviving, lower_size, higher_size):
    """Coefficient e is the adjacent comparison at tail threshold e + 1."""
    gain = convolve(surviving[lower_size], ordinary[higher_size])
    loss = convolve(ordinary[lower_size], surviving[higher_size])
    for increment, decrement in zip(gain, loss, strict=True):
        add_polynomial(increment, decrement, -1)
    return gain


def strip_endpoint_factors(polynomial):
    nonzero = {degree: c for degree, c in polynomial.items() if c}
    if not nonzero:
        return [], 0, 0
    lowest, highest = min(nonzero), max(nonzero)
    denominator = lcm(*(coefficient.denominator for coefficient in nonzero.values()))
    coefficients = [int(nonzero.get(i, 0) * denominator) for i in range(lowest, highest + 1)]
    vanish_at_one = 0
    while len(coefficients) > 1 and sum(coefficients) == 0:
        for degree in range(1, len(coefficients) - 1):
            coefficients[degree] += coefficients[degree - 1]
        coefficients.pop()
        vanish_at_one += 1
    return coefficients, lowest, vanish_at_one


def bernstein_weights(coefficients):
    """Return scaled integer weights of q**j (1-q)**(degree-j)."""
    degree = len(coefficients) - 1
    weights = []
    for j in range(degree + 1):
        binomial = comb(degree, j)
        value = coefficients[0] * binomial
        for i in range(1, j + 1):
            binomial = binomial * (j - i + 1) // (degree - i + 1)
            value += coefficients[i] * binomial
        weights.append(value)
    return weights


def evaluate(polynomial, q):
    return sum(coefficient * q ** degree for degree, coefficient in polynomial.items() if coefficient)


def spine_sizes(n):
    while n:
        yield n
        n //= 2


def exposure(n):
    return sum(spine_sizes(n))
