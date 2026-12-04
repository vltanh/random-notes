"""Use all loci to calibrate quartet tests after selecting a maximum-support guide."""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb, erf, erfc, exp, expm1, inf, log, pi, sqrt
from pathlib import Path
import json


def categorical_counts(n):
    """Enumerate counts and their multinomial coefficient under equal weights."""
    for x in range(n + 1):
        first = comb(n, x)
        remain = n - x
        for y in range(remain + 1):
            yield (x, y, remain - y), first * comb(remain, y)


def winner(scores):
    """Maximize support with the fixed candidate order as the tie-break."""
    return max(range(len(scores)), key=scores.__getitem__)


def exact_single_quartet(counts, conditional):
    """Exact star and T1 tests when the guide maximizes the three local counts."""
    if len(counts) != 3 or any(type(count) is not int or count < 0 for count in counts):
        raise ValueError("The quartet needs three nonnegative integer counts")
    major = winner(counts)
    return exact_multinomial(counts, major, conditional)


def exact_multinomial(counts, major, conditional=False):
    n = sum(counts)
    i, j = (other for other in range(3) if other != major)
    minor_total = counts[i] + counts[j]
    major_count = counts[major]
    imbalance = abs(counts[i] - counts[j])
    dispersion = sum(c * c for c in counts)
    fair_total = fair_tail = order_tail = 0
    minor_total_weight = minor_tail = 0
    for possible, weight in categorical_counts(n):
        if conditional and winner(possible) != major:
            continue
        fair_total += weight
        if sum(c * c for c in possible) >= dispersion:
            fair_tail += weight
        if possible[major] <= major_count:
            order_tail += weight
        if possible[major] == major_count:
            minor_total_weight += weight
            if abs(possible[i] - possible[j]) >= imbalance:
                minor_tail += weight
    if not conditional:
        assert fair_total == 3 ** n and minor_total_weight == comb(n, major_count) * 2 ** minor_total
    minor = Fraction(minor_tail, minor_total_weight)
    order = Fraction(order_tail, fair_total)
    return {"guide_split": major, "star": Fraction(fair_tail, fair_total),
            "equal_minors": minor, "order": order, "t1": min(1, 2 * min(minor, order))}


def observed_data(case):
    """Return per-locus multiplicities, guide score vectors and target labels."""
    guides = case["guides"]
    target = case["target"]
    if not guides or type(target) is not int or target < 0:
        raise ValueError("Provide guides and a nonnegative quartet index")
    width = len(guides[0]["splits"])
    if target >= width or any(len(guides[i]["splits"]) != width for i in range(len(guides))):
        raise ValueError("All guides need splits on the same nonempty quartet list")
    if any(bit not in (0, 1, 2) for g in guides for bit in g["splits"]):
        raise ValueError("Every guide must be resolved on these quartets")
    rows = []
    for row in case["histories"]:
        gene = row["splits"]
        count = row["count"]
        if len(gene) != width or any(bit not in (None, 0, 1, 2) for bit in gene):
            raise ValueError("Loci need one topology or null per listed quartet")
        if type(count) is not int or count < 1:
            raise ValueError("History multiplicities must be positive integers")
        scores = tuple(sum(a == b for a, b in zip(gene, guide["splits"])) for guide in guides)
        rows.append((count, scores, gene[target]))
    if not rows:
        raise ValueError("Provide at least one observed locus")
    return rows


def truncation(margins, slopes, observed, lower=-inf, upper=inf):
    """Slice all observed guide score inequalities along the contrast line."""
    for margin, slope in zip(margins, slopes):
        if slope == 0:
            if margin < 0:
                raise ValueError("The observed guide does not maximize support")
            continue
        boundary = observed - margin / slope
        if slope > 0:
            lower = max(lower, boundary)
        else:
            upper = min(upper, boundary)
    if not lower <= observed <= upper:
        raise ValueError("The observed contrast lies outside the guide's selection interval")
    return lower, upper


def normal_log_survival(z):
    if z == inf:
        return -inf
    if z < 8:
        return log(erfc(z / sqrt(2)) / 2)
    # A finite continued fraction for the inverse Mills ratio avoids underflow.
    remainder = 0.0
    for k in range(32, 0, -1):
        remainder = k / (z + remainder)
    return -z * z / 2 - log(2 * pi) / 2 - log(z + remainder)


def normal_interval_log_mass(lower, upper):
    if lower == upper:
        return -inf
    if upper <= 0:
        return normal_interval_log_mass(-upper, -lower)
    if lower >= 0:
        left = normal_log_survival(lower)
        right = normal_log_survival(upper)
        if right == left:
            return -inf
        return left + log(-expm1(right - left))
    return log((erf(upper / sqrt(2)) - erf(lower / sqrt(2))) / 2)


def conditional_normal(observed, bounds, two_sided):
    lower, upper = bounds
    log_left = normal_interval_log_mass(lower, observed)
    log_right = normal_interval_log_mass(observed, upper)
    scale = max(log_left, log_right)
    if scale == -inf:
        raise ArithmeticError("The normal probability of the selection interval underflowed")
    left, right = exp(log_left - scale), exp(log_right - scale)
    return 2 * min(left, right) / (left + right) if two_sided else left / (left + right)


def conditional_chi2(observed, bounds):
    """Upper tail of a standard chi radius with two degrees of freedom."""
    lower, upper = bounds
    span = ((upper - lower) * (upper + lower)) / 2
    cut = ((observed - lower) * (observed + lower)) / 2
    tail_span = ((upper - observed) * (upper + observed)) / 2
    if span <= 0:
        raise ArithmeticError("The star selection interval has zero length")
    return exp(-cut) * (-expm1(-tail_span)) / (-expm1(-span))


def cross_covariance(values, total, mean_guide, guide, j, mean_c):
    return sum(count * (scores[guide] - scores[j] - mean_guide) * (value - mean_c)
               for count, scores, value in values) / total


def scalar_pivot(rows, scores, guide, contrast, two_sided):
    n = sum(count for count, _, _ in rows)
    values = [(count, score, contrast[label]) for count, score, label in rows]
    mean = sum(count * value for count, _, value in values) / n
    sd = sqrt(sum(count * (value - mean) ** 2 for count, _, value in values) / n)
    if sd == 0:
        return 1.0, None
    observed = sqrt(n) * mean / sd
    score_gaps = [(scores[guide] - score_j) / sqrt(n) for score_j in scores]
    slopes = [cross_covariance(values, n, gap / sqrt(n), guide, j, mean) / sd
              for j, gap in enumerate(score_gaps)]
    bounds = truncation(score_gaps, slopes, observed)
    return conditional_normal(observed, bounds, two_sided), bounds


def radial_pivot(rows, scores, guide):
    n = sum(count for count, _, _ in rows)
    x = [(count, score, (label == 0) - (label == 2)) for count, score, label in rows]
    y = [(count, score, (label == 1) - (label == 2)) for count, score, label in rows]
    mx = sum(count * a for count, _, a in x) / n
    my = sum(count * b for count, _, b in y) / n
    a = sqrt(sum(count * (u - mx) ** 2 for count, _, u in x) / n)
    if a == 0:
        return 1.0, None
    b = sum(count * (u - mx) * (v - my) for (count, _, u), (_, _, v) in zip(x, y)) / (n * a)
    c = sqrt(sum(count * ((v - my) - b * (u - mx) / a) ** 2
                 for (count, _, u), (_, _, v) in zip(x, y)) / n)
    if c == 0:
        return 1.0, None
    u = sqrt(n) * mx / a
    v = (sqrt(n) * my - b * u) / c
    radius = sqrt(u * u + v * v)
    if radius == 0:
        return 1.0, None
    margins = [(scores[guide] - s) / sqrt(n) for s in scores]
    slopes = []
    for j, gap in enumerate(margins):
        cx = cross_covariance(x, n, gap / sqrt(n), guide, j, mx) / a
        cy = (cross_covariance(y, n, gap / sqrt(n), guide, j, my) - b * cx) / c
        slopes.append((cx * u + cy * v) / radius)
    bounds = truncation(margins, slopes, radius, lower=0)
    return conditional_chi2(radius, bounds), bounds


def analyze(case):
    rows = observed_data(case)
    guides = case["guides"]
    totals = [sum(count * scores[i] for count, scores, _ in rows) for i in range(len(guides))]
    g = winner(totals)
    major = guides[g]["splits"][case["target"]]
    j, k = (i for i in range(3) if i != major)
    intervals = {}
    selective = {}
    failures = {}
    for label, compute, args in (
        ("equal_minors", scalar_pivot, ({major: 0, j: 1, k: -1, None: 0}, True)),
        ("order", scalar_pivot, ({major: 2, j: -1, k: -1, None: 0}, False)),
        ("star", radial_pivot, ()),
    ):
        try:
            selective[label], interval = compute(rows, totals, g, *args)
            intervals[label] = printable_bounds(interval)
        except ArithmeticError as exc:
            selective[label] = None
            intervals[label] = None
            failures[label] = str(exc)
    minor, order = selective["equal_minors"], selective["order"]
    selective["t1"] = None if None in (minor, order) else min(1.0, 2 * min(minor, order))
    counts = [sum(c for c, _, label in rows if label == i) for i in range(3)]
    raw = unconditional_pvalues(counts, major)
    family_size = 4 * len(guides[g]["splits"])
    simultaneous = {"star": min(1, family_size * raw["star_marginal_bound"]),
                    "t1": min(1, family_size * raw["t1"])}
    return {"guide": guides[g]["name"], "quartet_counts": counts,
            "gaussian_selective": selective, "gaussian_ranges": intervals,
            "gaussian_failures": failures,
            "unconditional_finite": {key: str(value) for key, value in raw.items()},
            "simultaneous_finite": {key: str(value) for key, value in simultaneous.items()}}


def binomial_tails(n, observed, success, failure):
    coefficient = failure ** n
    left = right = 0
    for value in range(n + 1):
        if value <= observed:
            left += coefficient
        if value >= observed:
            right += coefficient
        coefficient = coefficient * (n - value) * success // ((value + 1) * failure)
    total = (success + failure) ** n
    return Fraction(left, total), Fraction(right, total)


def unconditional_pvalues(counts, major):
    n = sum(counts)
    j, k = (q for q in range(3) if q != major)
    minor, _ = binomial_tails(counts[j] + counts[k], min(counts[j], counts[k]), 1, 1)
    order, _ = binomial_tails(n, counts[major], 1, 2)
    star = min(1, 6 * min(min(binomial_tails(n, count, 1, 2)) for count in counts))
    return {"star_marginal_bound": star, "equal_minors": min(1, 2 * minor),
            "order": order, "t1": min(1, 2 * min(2 * minor, order))}


def printable_bounds(bounds):
    if bounds is None:
        return None
    return [str(value) if abs(value) == inf else value for value in bounds]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.case.read_text())
        if "counts" in data:
            result = {str(key): str(value) for key, value in exact_single_quartet(data["counts"], True).items()}
        else:
            result = analyze(data)
    except (OSError, ValueError, KeyError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
