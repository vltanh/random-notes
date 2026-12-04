"""Replay exact JC histogram laws and estimated-gene summary exponents."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import exp, factorial, isclose, log, sqrt


ZERO = (0, 0)
ONE = {ZERO: F(1)}
PAIR_NAMES = range(3)


def combine(*polynomials):
    answer = defaultdict(F)
    for factor, polynomial in polynomials:
        for monomial, coefficient in polynomial.items():
            answer[monomial] += factor * coefficient
    return {key: value for key, value in answer.items() if value}


def multiply(first, second):
    answer = defaultdict(F)
    for (y, r), factor in first.items():
        for (u, v), coefficient in second.items():
            answer[y + u, r + v] += factor * coefficient
    return dict(answer)


def pattern_polynomials(sister):
    """Characters have eigenvalue exp(-length), model rate is one."""
    pair_identity = [
        {ZERO: F(1, 4), ((2, 0) if i == sister else (0, 2)): F(3, 4)}
        for i in PAIR_NAMES
    ]
    triple = combine((F(-2, 16), ONE), *((F(1, 4), p) for p in pair_identity),
                     (F(6, 16), {(1, 2): F(1)}))
    pair_only = [combine((1, p), (-1, triple)) for p in pair_identity]
    distinct = combine((1, ONE), *((-1, p) for p in pair_identity), (2, triple))
    return [triple, *pair_only, distinct]


def integrate(poly, age_a, age_b, history):
    """age_a and age_b specify exp(-a) and exp(-b) as rationals."""
    relative = age_b / age_a
    value = F(0)
    for (y, r), coefficient in poly.items():
        if history == "early":
            factor = (age_a**y * age_b**r * (1 - relative**(1+y))
                      / ((1+y) * (1+r)))
        else:
            factor = relative * age_b**(y+r) / ((3+y+r) * (1+r))
        value += coefficient * factor
    return value


def compositions(n, parts):
    if parts == 1:
        yield (n,)
        return
    for first in range(n + 1):
        for tail in compositions(n - first, parts - 1):
            yield (first, *tail)


def histograms(m, age_a, age_b):
    powers = []
    for sister in PAIR_NAMES:
        row = []
        for polynomial in pattern_polynomials(sister):
            sequence = [ONE]
            for _ in range(m):
                sequence.append(multiply(sequence[-1], polynomial))
            row.append(sequence)
        powers.append(row)
    early = [dict() for _ in PAIR_NAMES]
    deep = {}
    for counts in compositions(m, 5):
        copies = factorial(m)
        for x in counts:
            copies //= factorial(x)
        deep[counts] = F(0)
        for sister, row in enumerate(powers):
            polynomial = ONE
            for category, count in enumerate(counts):
                polynomial = multiply(polynomial, row[category][count])
            deep[counts] += copies * integrate(polynomial, age_a, age_b, "deep")
            early[sister][counts] = copies * integrate(polynomial, age_a, age_b, "early")
    return deep, early


def hamming(counts):
    # Exactly two positions match only in the all-equal or own pair category.
    return tuple(sum(counts) - counts[0] - counts[i + 1] for i in PAIR_NAMES)


def raw_tree(values, first):
    other = [values[i] for i in PAIR_NAMES if i != first]
    root = sum(other) / 2
    return tuple(values[i] if i == first else root for i in PAIR_NAMES)


def admissible(scores):
    best = min(scores)
    return [i for i in PAIR_NAMES if scores[i] == best]


def clipped_age(score, sites, eta=0.25):
    cap = (sites + 1)**(-eta)
    return -log(max(1 - 4 * score / (3 * sites), cap)) / 2


def weighted_moment(scores, tilt):
    return sum(float(mass) * exp(tilt * difference) for difference, mass in scores.items())


def cramer_exponent(scores):
    assert sum(scores.values()) == 1
    assert sum(difference * float(mass) for difference, mass in scores.items()) < 0
    left, right = 0.0, 1.0
    while weighted_moment(scores, right) < weighted_moment(scores, right / 2):
        right *= 2
    for _ in range(65):
        lo = (2 * left + right) / 3
        hi = (left + 2 * right) / 3
        if weighted_moment(scores, lo) < weighted_moment(scores, hi):
            right = hi
        else:
            left = lo
    return -log(weighted_moment(scores, (left + right) / 2))


def vote_exponent(r, q):
    moment = 1 - r - q + 2 * sqrt(r * q)
    return -log(moment)


def summaries(law, m):
    completed = [F(0)] * 3
    abstaining = [F(0)] * 3
    # Represent a height feature by the values actually returned by the
    # estimator; matching real features are summed before computing weights.
    joint = defaultdict(lambda: [F(0)] * 3)
    scores = defaultdict(F)
    for histogram, mass in law.items():
        raw = hamming(histogram)
        winners = admissible(raw)
        if len(winners) == 1:
            abstaining[winners[0]] += mass
        ages = tuple(clipped_age(x, m) for x in raw)
        draw = mass / len(winners)
        for first in winners:
            completed[first] += draw
            tree = raw_tree(ages, first)
            scores[tree[0] - tree[1]] += draw
            z = (tree[first], next(tree[i] for i in PAIR_NAMES if i != first), len(winners))
            joint[z][first] += draw
    for values in (completed, abstaining):
        assert values[0] > values[1] == values[2] > 0
    summary_affinity = 0.0
    for true, other, other_again in joint.values():
        assert true >= other == other_again > 0
        summary_affinity += float(other) + 2 * sqrt(true * other)
    return (vote_exponent(*completed[:2]), vote_exponent(*abstaining[:2]),
            cramer_exponent(scores), -log(summary_affinity))


def main():
    count = 0
    for a, b in [(F(1, 2), F(1, 3)), (F(2, 3), F(1, 4)), (F(3, 4), F(1, 2))]:
        for m in range(1, 7):
            deep, early = histograms(m, a, b)
            law = {x: deep[x] + early[0][x] for x in deep}
            alternative = {x: deep[x] + early[1][x] for x in deep}
            assert sum(law.values()) == 1
            vote, abstain, mean, calibrated = summaries(law, m)
            exact = -log(sum(sqrt(law[x] * alternative[x]) for x in law))
            assert min(vote, abstain, mean, calibrated) > 0
            assert exact + 1e-12 >= calibrated >= max(vote, abstain, mean) - 1e-12
            if m == 1:
                assert mean > vote + 1e-8
                assert all(isclose(x, exact, abs_tol=1e-12) for x in (mean, abstain, calibrated))
            count += 1
            if a == F(1, 2) and m in (1, 3, 6):
                print(f"m={m}, completed/abstaining vote, STEAC, weighted, full: "
                      + " ".join(f"{x:.9f}" for x in (vote, abstain, mean, calibrated, exact)))
    stability = 0
    for sister, y, gap in product(range(3), range(4), range(5)):
        actual = tuple(F(y if i == sister else y + gap) for i in PAIR_NAMES)
        for error in product((F(-1, 2), F(-1, 4), F(0), F(1, 4), F(1, 2)), repeat=3):
            scores = tuple(x + delta for x, delta in zip(actual, error))
            for first in admissible(scores):
                estimated = raw_tree(scores, first)
                assert max(abs(x-y) for x, y in zip(estimated, actual)) <= 3 * max(map(abs, error))
                stability += 1
    print(f"Exact integrated histogram and exponent cases: {count}")
    print(f"Exact UPGMA stability fixtures: {stability}")


if __name__ == "__main__":
    main()
