"""Replay polynomial certificates and exact injection identities."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from lineages import (add_polynomial, balanced_families, bernstein_weights,
                      convolve, evaluate, exposure, rate, strip_endpoint_factors,
                      tail_gain, transition)


def equal_polynomials(a, b):
    return all(a.get(power, 0) == b.get(power, 0) for power in a.keys() | b.keys())


def injection_identity(ordinary, surviving, size):
    for count in range(1, size + 2):
        increment = Counter(ordinary[size + 1][count])
        if count <= size:
            add_polynomial(increment, ordinary[size][count], -1)
            add_polynomial(increment, surviving[size][count])
        add_polynomial(increment, surviving[size][count - 1], -1)
        assert not any(increment.values())


def check(maximum_leaves):
    ordinary, surviving = balanced_families(maximum_leaves - 1)
    for size in range(1, maximum_leaves - 1):
        injection_identity(ordinary, surviving, size)

    thresholds = comparisons = weights = 0
    for leaves in range(4, maximum_leaves + 1):
        for lower in range(1, leaves // 2):
            higher = leaves - lower - 1
            old = convolve(ordinary[lower], ordinary[higher + 1])
            new = convolve(ordinary[lower + 1], ordinary[higher])
            gain = tail_gain(ordinary, surviving, lower, higher)
            suffix = Counter()
            for threshold in range(leaves, 2, -1):
                add_polynomial(suffix, new[threshold])
                add_polynomial(suffix, old[threshold], -1)
                assert equal_polynomials(suffix, gain[threshold - 1])
                coefficients, _, _ = strip_endpoint_factors(gain[threshold - 1])
                basis = bernstein_weights(coefficients)
                assert all(weight >= 0 for weight in basis), (leaves, lower, threshold)
                thresholds += 1
                weights += len(basis)
            comparisons += 1

    exposure_sum = [0] * maximum_leaves
    for size in range(2, maximum_leaves):
        low, high = size // 2, (size + 1) // 2
        exposure_sum[size] = rate(size) + exposure_sum[low] + exposure_sum[high]
        assert exposure_sum[size] - exposure_sum[size - 1] == exposure(size - 1)
        assert equal_polynomials(ordinary[size][size], {exposure_sum[size]: Fraction(1)})
        assert equal_polynomials(transition(size, size), {rate(size): Fraction(1)})

    point = Fraction(1, 2)
    ratio_four = evaluate(surviving[4][4], point) / evaluate(ordinary[4][4], point)
    ratio_five = evaluate(surviving[5][4], point) / evaluate(ordinary[5][4], point)
    assert ratio_four == Fraction(1, 128)
    assert ratio_five == Fraction(191, 24256)
    assert ratio_five - ratio_four == Fraction(3, 48512)

    return {
        "adjacent_split_comparisons": comparisons,
        "bernstein_weights": weights,
        "conditional_survival_at_count_four": [str(ratio_four), str(ratio_five)],
        "maximum_leaves": maximum_leaves,
        "nonconstant_tail_certificates": thresholds,
        "polynomial_injection_identities": maximum_leaves - 2,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum-leaves", type=int, default=17)
    arguments = parser.parse_args()
    if arguments.maximum_leaves < 6:
        parser.error("--maximum-leaves must be at least 6 for the obstruction fixture")
    print(json.dumps(check(arguments.maximum_leaves), indent=2, sort_keys=True))
