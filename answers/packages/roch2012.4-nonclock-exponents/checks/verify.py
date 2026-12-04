"""Exact substitution-length correction and numerical checks of its exponents."""

from fractions import Fraction as Q
from itertools import combinations
from math import exp, expm1, log, sqrt
from random import Random

PAIRS = tuple(combinations(range(3), 2))
TRUE_CHERRY = (0, 1)


def gene_observation(tips, inner, ancestral, tips_end, species_root, first, last, cherry, scale):
    """Rooted gene lengths obtained by integrating rates along each ancestral path."""
    assert last > max(first, species_root)
    assert first >= species_root or cherry == TRUE_CHERRY

    def from_tip(taxon, time):
        stop = tips_end if taxon < 2 else species_root
        pendant = tips[taxon] * min(time, stop)
        ab_segment = inner * max(0, min(time, species_root) - stop)
        root_segment = ancestral * max(0, time - species_root)
        return scale * (pendant + ab_segment + root_segment)

    root_depths = tuple(from_tip(i, last) for i in range(3))
    cherry_internal = from_tip(cherry[0], last) - from_tip(cherry[0], first)
    assert cherry_internal == from_tip(cherry[1], last) - from_tip(cherry[1], first)
    patristic = {(i, j): root_depths[i] + root_depths[j] - (2 * cherry_internal if (i, j) == cherry else 0)
                 for i, j in PAIRS}
    return root_depths, patristic


def corrected(root_depths, patristic, pair_for_scale=None):
    denominator = Q(1)
    if pair_for_scale is not None:
        i, j = pair_for_scale
        denominator = abs(root_depths[i] - root_depths[j])
        assert denominator > 0
    return {(i, j): ((patristic[i, j] - root_depths[i] - root_depths[j]) / 2 + root_depths[0])
                    / denominator
            for i, j in PAIRS}


def check_exact_correction():
    rng = Random(99)
    checks = 0
    for _ in range(90):
        tips = tuple(Q(rng.randrange(1, 15), 5) for _ in range(3))
        inner, ancestral = Q(rng.randrange(1, 10), 3), Q(rng.randrange(1, 10), 4)
        tips_end, species_root = Q(2), Q(5)
        beta = (tips[0] * tips_end + inner * (species_root - tips_end),
                tips[1] * tips_end + inner * (species_root - tips_end),
                tips[2] * species_root)
        nonconstant = next(((i, j) for i, j in PAIRS if beta[i] != beta[j]), None)
        if nonconstant is None:
            continue
        minimum = dict.fromkeys(PAIRS, float("inf"))
        normalized_minimum = minimum.copy()
        reached_early = False
        for locus in range(14):
            early = locus % 4 == 0 or rng.randrange(3) == 0
            cherry = TRUE_CHERRY if early else rng.choice(PAIRS)
            first = species_root - Q(rng.randrange(1, 15), 5) if early else species_root + Q(rng.randrange(1, 50), 8)
            last = max(first, species_root) + Q(rng.randrange(1, 50), 6)
            scale = Q(rng.randrange(1, 100), rng.randrange(1, 50))
            heights, patristic = gene_observation(
                tips, inner, ancestral, tips_end, species_root, first, last, cherry, Q(1))
            scaled_heights, scaled_patristic = gene_observation(
                tips, inner, ancestral, tips_end, species_root, first, last, cherry, scale)
            fixed = corrected(heights, patristic)
            normalized = corrected(scaled_heights, scaled_patristic, nonconstant)
            for pair in PAIRS:
                time = first if pair == cherry else last
                distance_from_root = time - species_root
                mutation_time = distance_from_root * (inner if distance_from_root < 0 else ancestral)
                expected = beta[0] + mutation_time
                assert fixed[pair] == expected
                assert normalized[pair] == expected / abs(beta[nonconstant[0]] - beta[nonconstant[1]])
                minimum[pair] = min(minimum[pair], fixed[pair])
                normalized_minimum[pair] = min(normalized_minimum[pair], normalized[pair])
            reached_early |= early
            checks += 1
        assert reached_early
        assert min(minimum, key=minimum.get) == min(normalized_minimum, key=normalized_minimum.get) == TRUE_CHERRY
    # Raw uncorrected distances have the wrong means and lower endpoints for this model.
    beta_a, beta_b, beta_c, t = Q(5), Q(5), Q(1), Q(1)
    assert beta_c - beta_b + 2 * t < 0 and beta_c - beta_a + 2 * t < 0
    return checks


def early_moment(t, eta, s):
    gap = 1 - eta * s
    if abs(gap) < 1e-12:
        return t * exp(-t)
    if gap > 0:
        return exp(-eta * s * t) * -expm1(-gap * t) / gap
    return exp(-t) * -expm1(gap * t) / -gap


def mgf(t, eta, s):
    early = early_moment(t, eta, s) / (1 + s)
    late = exp(-t) * (1 + 1 / (1 + s) + 1 / (1 - s)) / 3
    return early + late


def exponent(t, eta):
    left, right = 0.0, 1.0 - 1e-14
    for _ in range(150):
        a = (2 * left + right) / 3
        b = (left + 2 * right) / 3
        if mgf(t, eta, a) < mgf(t, eta, b):
            right = b
        else:
            left = a
    return -log(mgf(t, eta, (left + right) / 2))


def topology_rate(t):
    q = exp(-t) / 3
    return -log(q + 2 * sqrt(q * (1 - 2 * q)))


def check_mgf_and_comparison():
    numerical = 0
    for t in (0.04, 0.4, 1.0, 3.2, 9.1):
        for s in (0.01, 0.12, 0.4, 0.75, 0.91):
            original = (3 * exp(-s * t) - s * s * exp(-t)) / (3 * (1 - s * s))
            assert abs(original - mgf(t, 1, s)) <= 2e-15 * max(1.0, original)
            for eta in (0.2, 0.8, 1, 1.5, 6):
                count = 3000
                step = t / count
                integral = step * sum(exp(-y - s * eta * (t - y))
                                      for i in range(count) for y in [(i + 0.5) * step])
                assert abs(integral - early_moment(t, eta, s)) <= 1e-6
                numerical += 1
        rates = [exponent(t, eta) for eta in (0.12, 0.3, 0.8, 1, 2.7, 15, 800)]
        assert 0 < rates[0] and rates[-1] < t and rates == sorted(set(rates))

    tiny = 1e-3
    for eta in (0.25, 0.5, 1, 2):
        assert abs(exponent(tiny, eta) / (tiny * tiny) - 3 / 8) < 0.002
    assert abs(topology_rate(tiny) / (tiny * tiny) - 3 / 4) < 0.002
    large = 100.0
    for eta in (0.1, 0.25, 0.5, 0.75):
        assert abs(exponent(large, eta) - (eta * large + log(2 * (1 - eta)))) < 1e-4
    assert exponent(large, 0.4) < topology_rate(large) < exponent(large, 0.5)
    assert exponent(large, 2) > 0.98 * large
    return numerical


if __name__ == "__main__":
    print("Exact nonclock and shared-locus-scale checks:", check_exact_correction())
    print("MGF clock reductions, quadrature and comparisons:", check_mgf_and_comparison())
