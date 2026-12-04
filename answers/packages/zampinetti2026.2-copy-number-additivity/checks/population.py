"""Certified population mismatches for the Appendix A.1 synthetic simulator."""

from fractions import Fraction
from itertools import product
from math import factorial

import numpy as np

B = 2**31
H = 2**96
N = 48
K = 8
BINS = 1000
EVENT_MEAN = 5
SEGMENT_MEAN = 200
STATES = np.array(list(product(range(K + 1), repeat=2)), dtype=np.int64)
PROBABILITY_ERROR = Fraction(1024, B)


def exp_minus_lower(x, n):
    """Lower bound for exp(-x), with relative error less than 1/H."""
    term = total = Fraction(1)
    for i in range(1, n + 1):
        term *= Fraction(x, i)
        total += term
    next_term = term * Fraction(x, n + 1)
    tail = next_term / (1 - Fraction(x, n + 2))
    assert tail * H < total
    return 1 / (total + tail)


def poisson_lower_grid(x, n):
    """Integer lower coefficients on denominator H, within 2/H of truth."""
    mass = exp_minus_lower(x, 800 if x == SEGMENT_MEAN else 100)
    coefficients = []
    for i in range(n + 1):
        if i:
            mass *= Fraction(x, i)
        coefficients.append(int(mass * H))
    return coefficients


def shift_kernel():
    """Uniformized event shifts on grid B; row 0 observes copy at bin 0."""
    pmf = poisson_lower_grid(SEGMENT_MEAN, BINS - 1)
    cdf = pmf[0]
    survival_sum = 0
    left = [0]
    both = [0]
    for j in range(BINS - 1):
        cdf += pmf[j + 1]
        survival_sum += H - cdf
        left.append(cdf)
        both.append(survival_sum)
    right = [H] * BINS
    shifts = []
    # Poisson mean five divided by uniformization rate two and two signs.
    for inc, weights in [((1, 0), left), ((0, 1), right), ((1, 1), both)]:
        weights = np.array(
            [EVENT_MEAN * weight * B // (4 * H * BINS) for weight in weights],
            dtype=np.int64,
        )
        for sign in (-1, 1):
            endpoints = np.clip(STATES + sign * np.array(inc), 0, K)
            shifts.append((weights, endpoints @ np.array([K + 1, 1])))
    stay = B - sum(weights for weights, _ in shifts)
    assert stay.min() >= 0
    # Each pre-rounding shift error is below 1/B. Six shifts, including
    # their complementary self-weight, cost at most 12/B in row TV.
    assert Fraction(2 * BINS**2 * EVENT_MEAN, 4 * H * BINS) < 1 / Fraction(B)
    return stay, shifts


def compute_mismatches():
    """Match values for depth d=0,1,2 and leg k=1,2,3,4."""
    stay, shifts = shift_kernel()
    rows = np.arange(BINS)[:, None]
    index = np.arange(len(STATES))
    gradient = STATES[:, 1] - STATES[:, 0] + K
    initial = np.full(BINS, 2 * (K + 2), dtype=np.int64)
    initial[0] = 2  # State (0, 2) for a fixed zero before the first bin.
    forward = np.zeros((BINS, len(STATES)), dtype=np.int64)
    forward[rows[:, 0], initial] = B
    start = forward.copy()
    reward = np.eye(2 * K + 1, dtype=np.int64)[gradient] * B
    backward = np.broadcast_to(reward, (BINS, *reward.shape)).copy()
    weights = {
        k: np.array([value * B // H for value in poisson_lower_grid(2 * k, N)])
        for k in range(1, 5)
    }
    for k in weights:
        mean = 2 * k
        tail = Fraction(mean**(N + 1), factorial(N + 1)) / (1 - Fraction(mean, N + 2))
        assert tail < 1 / Fraction(B)
    ancestors = {d: forward * weights[d][0] for d in (1, 2)}
    diagonal = backward[:, index, gradient]
    matches = {k: diagonal * weights[k][0] for k in weights}
    for n in range(1, N + 1):
        fw_new = forward * stay[:, None]
        bw_new = backward * stay[:, None, None]
        for weight, destination in shifts:
            np.add.at(fw_new, (rows, destination), forward * weight[:, None])
            bw_new += backward[:, destination, :] * weight[:, None, None]
        forward = fw_new // B
        backward = bw_new // B
        for d in ancestors:
            ancestors[d] += forward * weights[d][n]
        diagonal = backward[:, index, gradient]
        for k in matches:
            matches[k] += diagonal * weights[k][n]
    ancestors = {0: start, **{d: matrix // B for d, matrix in ancestors.items()}}
    matches = {k: matrix // B for k, matrix in matches.items()}

    midpoint = {}
    for d, ancestor in ancestors.items():
        for k, match in matches.items():
            per_bin = (ancestor * match).sum(axis=1)
            # Convert to Python integers before summing across bins.
            total = sum(map(int, per_bin[1:]))
            for first_bin in (False, True):
                use_total = total + (int(per_bin[0]) if first_bin else 0)
                count = BINS if first_bin else BINS - 1
                mismatch = Fraction(count, BINS) - Fraction(use_total, BINS * B**2)
                midpoint[first_bin, d, k] = mismatch
    return midpoint


def correction_interval(lo, hi, epsilon):
    """Rigorous monotone log-series enclosure for either convention."""
    xlo = Fraction(K + 1, K) * lo - epsilon
    xhi = Fraction(K + 1, K) * hi - epsilon
    assert 0 < xlo <= xhi < 1
    assert hi < Fraction(K, K + 1) - Fraction(1, 10**9)
    n = 12

    def series(x):
        return sum(x**j / j for j in range(1, n + 1))

    tail = xhi ** (n + 1) / ((n + 1) * (1 - xhi))
    return series(xlo) / (K + 1), (series(xhi) + tail) / (K + 1)


def quartet_intervals(mismatches, first_bin):
    epsilon = Fraction(1, 10**10) if first_bin else Fraction(0)

    def leg(d, k):
        p = mismatches[first_bin, d, k]
        return correction_interval(p - PROBABILITY_ERROR, p + PROBABILITY_ERROR, epsilon)

    within = [(0, 1), (0, 2), (2, 1), (2, 2)]
    cross_ac_bd = [(0, 1), (0, 3), (1, 1), (1, 3)]
    cross_ad_bc = [(0, 1), (0, 4), (1, 1), (1, 2)]
    sums = [tuple(map(sum, zip(*(leg(d, k) for d, k in terms))))
            for terms in (within, cross_ac_bd, cross_ad_bc)]
    # Common cross-sum terms cancel, so the contrast uses four intervals.
    a, b, c, d = (leg(0, 3), leg(1, 3), leg(0, 4), leg(1, 2))
    contrast = a[0] + b[0] - c[1] - d[1], a[1] + b[1] - c[0] - d[0]
    assert sums[2][0] > sums[0][1]
    assert Fraction(1, 10**4) < contrast[0] <= contrast[1] < Fraction(2, 10**4)
    return sums, contrast


if __name__ == "__main__":
    assert (12 + 81) * 4 + 2 * (N + 1) + 1 + 81 + (
        12 + 1
    ) * 8 + 2 * (N + 1) + 1 + 1 < 1024
    mismatches = compute_mismatches()
    for first_bin in (False, True):
        sums, contrast = quartet_intervals(mismatches, first_bin)
        name = "native" if first_bin else "paper"
        print(name, "ordered quartet intervals",
              [tuple(f"{float(x):.10f}" for x in bounds) for bounds in sums])
        print(name, "certified cross-sum contrast",
              tuple(f"{float(x):.10f}" for x in contrast))
