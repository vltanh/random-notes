"""Exact JC locus laws and finite GLASS checks, plus critical-window fixtures."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, exp, expm1, factorial, isclose, log, log1p, sqrt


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


def minimum_risk(m, loci, histogram):
    """Compute joint minima via the threefold discrete difference of the CDF."""
    distances = [(hamming(counts), mass) for counts, mass in histogram.items()]
    survival = {}
    for cutoffs in product(range(m + 2), repeat=3):
        probability = sum((mass for scores, mass in distances
                           if all(x >= y for x, y in zip(scores, cutoffs))), F(0))
        survival[cutoffs] = probability**loci
    loss = F(0)
    total = F(0)
    for scores in product(range(m + 1), repeat=3):
        mass = sum((-1)**sum(bits) * survival[tuple(x + b for x, b in zip(scores, bits))]
                   for bits in product(range(2), repeat=3))
        assert mass >= 0
        total += mass
        best = min(scores)
        loss += mass * (1 - F(scores[0] == best, scores.count(best)))
    assert total == 1
    return loss


def pair_zero_exact(m, d):
    # d is exp(-age), so d^2 is the pair eigenvalue at divergence.
    return sum(F(comb(m, j) * 3**j, 4**m * (1 + 2*j)) * d**(2*j)
               for j in range(m + 1))


def pair_zero_numeric(m, d):
    # Stable expectation of 1/(1+2J), J binomial with p=3d²/(1+3d²).
    substitution = 3 * d**2
    p = substitution / (1 + substitution)
    from math import lgamma

    terms = []
    for j in range(m + 1):
        log_term = lgamma(m + 1) - lgamma(j + 1) - lgamma(m - j + 1)
        log_term += j * log(p) + (m - j) * log1p(-p)
        terms.append(exp(log_term) / (1 + 2*j))
    return ((1 + substitution) / 4)**m * sum(terms)


def zero_window_risk(loci, wrong, overlap):
    # Conditional on treating the correct pair's minimum as already zero.
    # One wrong match costs 1/2, two cost 2/3.
    absent_one = exp(loci * log1p(-wrong))
    absent_both = exp(loci * log1p(-2 * wrong + overlap))
    return (2 - absent_one - absent_both) / 3


def brute_patterns(y, r, sister):
    """Independent site probabilities by summing internal nucleotide states."""
    pairs = [(0, 1), (0, 2), (1, 2)]
    pair = pairs[sister]
    outgroup = next(x for x in PAIR_NAMES if x not in pair)

    def transition(u, v, eig):
        return (1 + (3 if u == v else -1) * eig) / 4

    probs = [F(0)] * 5
    for letters in product(range(4), repeat=3):
        if len(set(letters)) == 1:
            category = 0
        else:
            category = next((i + 1 for i, (u, v) in enumerate(pairs)
                             if letters[u] == letters[v]), 4)
        for root, inner in product(range(4), repeat=2):
            mass = transition(root, inner, r / y) * transition(root, letters[outgroup], r)
            for i in pair:
                mass *= transition(inner, letters[i], y)
            probs[category] += mass / 4
    return probs


def main():
    independent = 0
    for y, r in [(F(1, 2), F(1, 4)), (F(2, 3), F(1, 2)),
                 (F(3, 4), F(1, 8)), (F(1, 3), F(1, 3))]:
        for sister in PAIR_NAMES:
            expected = brute_patterns(y, r, sister)
            calculated = [sum(factor * y**i * r**j for (i, j), factor in poly.items())
                          for poly in pattern_polynomials(sister)]
            assert expected == calculated
            independent += len(calculated)
    exact_histograms = 0
    for a, b in [(F(1, 2), F(1, 3)), (F(2, 3), F(1, 4)), (F(3, 4), F(1, 2))]:
        previous = 1.0
        deep_probability = b / a
        for m in range(1, 6):
            deep, early = histograms(m, a, b)
            distributions = [{x: deep[x] + column[x] for x in deep} for column in early]
            sister, alternate, _ = distributions
            assert sum(deep.values()) == deep_probability
            assert all(sum(dist.values()) == 1 and min(dist.values()) > 0
                       for dist in distributions)
            for k, d in enumerate((a, b, b)):
                assert sum(p for x, p in sister.items() if hamming(x)[k] == 0) == pair_zero_exact(m, d)
            for perm in permutations(PAIR_NAMES):
                for x in sister:
                    original = (x[0], *(x[p + 1] for p in perm), x[4])
                    assert distributions[perm[0]][x] == sister[original]
            affinity = sum(sqrt(float(sister[x] * alternate[x])) for x in sister)
            assert float(deep_probability) < affinity < 1
            assert affinity <= previous
            previous = affinity
            if m <= 3:
                for loci in (1, 2, 6):
                    exact = minimum_risk(m, loci, sister)
                    if loci == 1:
                        direct = F(0)
                        for x, mass in sister.items():
                            scores = hamming(x)
                            minimum = min(scores)
                            direct += mass * (1 - F(scores[0] == minimum, scores.count(minimum)))
                        assert exact == direct
                    assert 0 < exact < 1
            exact_histograms += 1
    windows = 0
    for d in (0.2, 0.5, 0.7):
        base = (1 + 3 * d**2) / 4
        kappa = (1 + 3 * d**2) / (6 * d**2)
        for m in (200, 300, 400):
            wrong = pair_zero_numeric(m, d)
            assert isclose(m * wrong / base**m, kappa, rel_tol=0.03)
            for mu in (0.1, 0.3, 1, 3):
                loci = round(mu / wrong)
                overlap = wrong * 0.8**m
                z = -expm1(-mu)
                assert isclose(zero_window_risk(loci, wrong, overlap), z - z*z/3, abs_tol=2e-12)
                windows += 1
    print(f"Exact independent JC site-pattern probabilities: {independent}")
    print(f"Exact integrated histogram families: {exact_histograms}")
    print(f"Poisson-window calibrations: {windows}")
    m = 3
    deep, early = histograms(m, F(1, 2), F(1, 3))
    true = {x: deep[x] + early[0][x] for x in deep}
    other = {x: deep[x] + early[1][x] for x in deep}
    rho = sum(sqrt(float(true[x] * other[x])) for x in true)
    print(f"Three sites, a=log 2, b=log 3, likelihood exponent {-log(rho):.9f}")
    print("Three-site exact GLASS risk at L=1000:", float(minimum_risk(m, 1000, true)))


if __name__ == "__main__":
    main()
