"""Numerical checks for the endpoint coefficient and finite-site comparison."""
import json
import math
from pathlib import Path


def gauss_rule(order):
    """Return Gauss–Legendre nodes and weights on [-1, 1]."""
    def polynomial(x):
        previous, current = 1.0, x
        for degree in range(2, order + 1):
            previous, current = current, (
                (2 * degree - 1) * x * current - (degree - 1) * previous
            ) / degree
        derivative = order * (previous - x * current) / (1 - x * x)
        return current, derivative

    result = []
    for index in range(1, order // 2 + 1):
        root = math.cos(math.pi * (index - 0.25) / (order + 0.5))
        for _ in range(10):
            value, derivative = polynomial(root)
            root -= value / derivative
        _, derivative = polynomial(root)
        weight = 2 / ((1 - root * root) * derivative**2)
        result.extend(((root, weight), (-root, weight)))
    return result


RULE = gauss_rule(28)


def integral(function, left, right):
    if right <= left:
        return 0.0
    radius = (right - left) / 2
    midpoint = left + radius
    return radius * math.fsum(weight * function(midpoint + radius * node)
                              for node, weight in RULE)


def both_densities(x, d, f, a, b, density):
    """At t = a d + x, compute p, q and q-p using a common integration coordinate."""
    bottom = (x - (b - a) * d) / b
    top = x / a

    def kernel(v):
        # Rate t / (d + v), expressed relative to the lower endpoint.
        rate = a + (x - a * v) / (d + v)
        return math.exp(-v) * density(rate) / (d + v)

    lower = max(0, bottom)
    p = integral(kernel, lower, min(top, lower + 45))
    added = integral(kernel, max(-f, bottom), min(top, lower))
    difference = p * math.expm1(-f) + math.exp(-f) * added
    return p, math.exp(-f) * (p + added), difference


def whole_line(function, a, b, d, f):
    boundary = (b - a) * d
    af = a * f
    end_local = min(0.15 * a, boundary / 3)
    result = integral(function, -af, af)
    if af < end_local:
        result += integral(lambda z: function(math.exp(z)) * math.exp(z),
                           math.log(af), math.log(end_local))

    # Split the shared interval at both upper-rate boundaries and
    # resolve the exponentially smoothed tail in intervals of fixed width.
    cuts = sorted({max(end_local, point) for point in
                   (end_local, a, 4 * a, 12 * a, boundary - b * f, boundary)})
    cuts += [cuts[-1] + i * b for i in range(1, 38)]
    result += math.fsum(integral(function, left, right)
                        for left, right in zip(cuts, cuts[1:]))
    return result


def verify_continuous():
    coefficient_checks = score_checks = strip_checks = mass_checks = 0
    largest_remainder = worst_small_f_relative_error = slope_error = 0.0
    cases = ((1.0, 2.0, 0.0), (0.6, 2.9, 0.55),
             (2.0, 3.0, -0.6))
    for a, b, slope in cases:
        density = lambda r: (1 + slope * (2 * (r - a) / (b - a) - 1)) / (b - a)
        coefficient = a * density(a) / 4
        for d in (0.5, 1.0, 3.0, 12.0, 50.0, 160.0):
            normalized_by_f = {}
            for f in (1e-3, 1e-5, 1e-7, 1e-9):
                def evaluator(x):
                    return both_densities(x, d, f, a, b, density)

                def integrand(x):
                    p, q, diff = evaluator(x)
                    return (diff / (math.sqrt(p) + math.sqrt(q)))**2 if q else 0.0

                h2 = whole_line(integrand, a, b, d, f)
                normalized = d * h2 / (f * f)
                normalized_by_f[f] = normalized
                remainder = abs(normalized - coefficient * math.log(1 / f))
                largest_remainder = max(largest_remainder, remainder)
                assert remainder < 3.0 * (1 + coefficient), (a, b, slope, d, f, remainder)
                if f == 1e-9:
                    rel = abs(normalized / (coefficient * math.log(1 / f)) - 1)
                    worst_small_f_relative_error = max(worst_small_f_relative_error, rel)
                coefficient_checks += 1
                strip = integral(lambda x: evaluator(x)[1], -a * f, 0)
                strip_expected = a * density(a) * f * f / (2 * d)
                assert abs(strip / strip_expected - 1) < 0.015
                strip_checks += 1

                eta = min(a / 10, (b - a) * d / 4)
                lower = math.log(a * f)
                upper = math.log(eta + a * f)
                gap = integral(lambda z: evaluator(math.exp(z) - a * f)[2], lower, upper)
                second = integral(
                    lambda z: evaluator(math.exp(z) - a * f)[1] / math.exp(z), lower, upper
                )
                assert gap > 0 and second > 0
                signal = d * gap * gap / (second * f * f * (upper - lower))
                assert 0.10 * a * density(a) < signal < 3 * a * density(a)
                score_checks += 1

                if f == 1e-5:
                    mass = whole_line(lambda x: evaluator(x)[0], a, b, d, f)
                    assert abs(mass - 1) < 2e-9, (a, b, d, mass)
                    mass_checks += 1
            fitted_slope = (normalized_by_f[1e-9] - normalized_by_f[1e-5]) / math.log(1e4)
            relative_slope_error = abs(fitted_slope / coefficient - 1)
            slope_error = max(slope_error, relative_slope_error)
            assert relative_slope_error < 0.0003, (a, b, d, relative_slope_error)
    return dict(coefficient_checks=coefficient_checks, score_checks=score_checks,
                strip_checks=strip_checks, density_normalizations=mass_checks,
                max_absolute_normalized_remainder=largest_remainder,
                max_relative_leading_error_at_f_1e_9=worst_small_f_relative_error,
                max_relative_log_slope_error=slope_error)


def mismatch_count(s, k, lam, a, b):
    # Binomial probability is a polynomial in z = exp(-lambda T).
    # Conditional on R, averaging z**j over E is an elementary Laplace transform.
    moments = [integral(lambda r: math.exp(-j * lam * r * s) /
                       ((b - a) * (1 + j * lam * r)), a, b)
               for j in range(k + 1)]
    return [math.comb(k, j) * 0.75**j * math.fsum(
        (-1)**u * math.comb(j, u) * math.comb(k - j, v)
        * 0.25**(k - j - v) * 0.75**v * moments[u + v]
        for u in range(j + 1) for v in range(k - j + 1))
        for j in range(k + 1)]


def verify_finite_counts():
    checks = 0
    for d in (0.6, 2.5, 7):
        for k in (1, 2, 4, 8):
            p = mismatch_count(d, k, 0.4, 1, 2)
            assert abs(math.fsum(p) - 1) < 1e-12 and min(p) > 0
            ratios = []
            for f in (1e-3, 1e-5, 1e-7):
                q = mismatch_count(d - f, k, 0.4, 1, 2)
                assert abs(math.fsum(q) - 1) < 1e-12 and min(q) > 0
                ratios.append(math.fsum(((x - y) / (math.sqrt(x) + math.sqrt(y)))**2
                                        for x, y in zip(p, q)) / f**2)
                checks += 1
            assert max(ratios) < 1.01 * min(ratios)
    return checks


if __name__ == "__main__":
    report = verify_continuous()
    report["fixed_count_quadratic_checks"] = verify_finite_counts()
    report["method"] = "deterministic Gauss–Legendre quadrature and finite binomial mixtures"
    output = json.dumps(report, indent=2, sort_keys=True) + "\n"
    (Path(__file__).parent / "results.json").write_text(output)
    print(output, end="")
