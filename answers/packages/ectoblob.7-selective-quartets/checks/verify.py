"""Exact finite selective calibration and a Gaussian covariance/pivot replay."""

from fractions import Fraction as F
from itertools import combinations
from math import sqrt
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from selective_quartets import (analyze, categorical_counts, conditional_chi2, conditional_normal,
                                exact_multinomial, truncation, unconditional_pvalues, winner)


def five_taxon_trees():
    taxa = tuple(range(5))
    quartets = tuple(combinations(taxa, 4))
    cherries = tuple(combinations(taxa, 2))
    output = []
    for first, second in combinations(cherries, 2):
        if not set(first).isdisjoint(second):
            continue
        patterns = []
        for q in quartets:
            rows = set(q)
            pair = set(first) if set(first) <= rows else set(second)
            part = pair if q[0] in pair else rows - pair
            partner, = part - {q[0]}
            patterns.append(q.index(partner) - 1)
        output.append({"name": f"{first}|{second}", "splits": patterns})
    assert len(output) == 15
    return output


def finite_calibration():
    num = 0
    levels = (F(1, 20), F(1, 10), F(1, 4), F(1, 2))
    for n in range(13):
        by_guide = {g: [(xs, w, exact_multinomial(xs, g, True))
                        for xs, w in categorical_counts(n) if winner(xs) == g] for g in range(3)}
        for g, rows in by_guide.items():
            for common in (F(1, 3), F(2, 5), F(3, 5), F(9, 10), F(1)):
                p = [(1 - common) / 2] * 3
                p[g] = common
                observations = [(rows_p, w * p[0] ** xs[0] * p[1] ** xs[1] * p[2] ** xs[2])
                                for xs, w, rows_p in rows]
                for name in ("star", "t1", "equal_minors", "order"):
                    if name == "star" and common != F(1, 3):
                        continue
                    mass = sum(weight for _, weight in observations)
                    for level in levels:
                        rejected = sum(weight for tests, weight in observations if tests[name] <= level)
                        assert rejected <= level * mass, (n, g, common, name, level)
                        num += 1
    return num


def witness():
    guides = five_taxon_trees()
    configurations = [guides[i]["splits"] for i in (2, 3, 8)]
    weights = [[sum(a == b for a, b in zip(g["splits"], row)) for row in configurations]
               for g in guides]
    masses = {"all": 0, "selected": 0}
    rejection = {name: [0, 0] for name in ("equality_5pct", "t1_10pct")}
    for xs, coefficient in categorical_counts(12):
        probability = coefficient * 4 ** xs[0]
        g = winner([sum(a * b for a, b in zip(w, xs)) for w in weights])
        selected = g == 1
        masses["all"] += probability
        masses["selected"] += probability * selected
        raw = unconditional_pvalues(xs, major=0)
        fails = (raw["equal_minors"] <= F(1, 20), raw["t1"] <= F(1, 10))
        for name, reject in zip(rejection, fails):
            if reject:
                rejection[name][0] += probability
                rejection[name][1] += probability * selected
    unconditional = {name: F(x, masses["all"]) for name, (x, _) in rejection.items()}
    conditional = {name: F(y, masses["selected"]) for name, (_, y) in rejection.items()}
    assert F(masses["selected"], masses["all"]) == F(19327, 1417176)
    assert unconditional["equality_5pct"] < F(1, 20)
    assert unconditional["t1_10pct"] < F(1, 10)
    assert conditional == {"equality_5pct": F(32, 251), "t1_10pct": F(32, 251)}
    case = {"target": 0, "guides": guides, "histories": [
        {"splits": configurations[0], "count": 6}, {"splits": configurations[2], "count": 6}]}
    expected_fixture = json.loads((ROOT / "examples/guide-selection.json").read_text())
    assert case == expected_fixture
    return {"selection_probability": str(F(masses["selected"], masses["all"])),
            "conditional": {k: str(v) for k, v in conditional.items()},
            "unconditional": {k: str(v) for k, v in unconditional.items()},
            "witness": analyze(case)}


def gaussian_replay():
    rng = Random(18024)
    guide_weights = ((1, 0, 1), (-1, 1, 0), (0, -1, 2))
    shift = (0.7, -0.4, 0.0)
    direction = (0.2, 0.5, 0.3)
    norm = sqrt(sum(v * v for v in direction))
    direction = tuple(v / norm for v in direction)
    g = 0
    levels = (0.05, 0.2, 0.5, 0.8)
    retained = 0
    rejected = [[0] * len(levels) for _ in range(2)]
    for sample in range(30000):
        z = tuple(rng.gauss(0, 1) for _ in range(3))
        scores = [offset + sum(x * a for x, a in zip(z, w))
                  for offset, w in zip(shift, guide_weights)]
        if winner(scores) != g:
            continue
        retained += 1
        margins = [scores[g] - score for score in scores]
        changes = [tuple(a - b for a, b in zip(guide_weights[g], w)) for w in guide_weights]
        observed = sum(v * x for v, x in zip(direction, z))
        slopes = [sum(a * b for a, b in zip(delta, direction)) for delta in changes]
        scalar_bounds = truncation(margins, slopes, observed)
        scalar = conditional_normal(observed, scalar_bounds, True)
        for q in (observed - 0.3, observed + 0.3):
            shifted = [x + (q - observed) * sum(a * b for a, b in zip(w, direction))
                       for x, w in zip(scores, guide_weights)]
            assert (winner(shifted) == g) == (scalar_bounds[0] <= q <= scalar_bounds[1])
        r = sqrt(z[0] * z[0] + z[1] * z[1])
        slope = [(a * z[0] + b * z[1]) / r for a, b, _ in changes]
        radial_bounds = truncation(margins, slope, r, lower=0)
        radial = conditional_chi2(r, radial_bounds)
        for row, p in zip(rejected, (scalar, radial)):
            for i, level in enumerate(levels):
                row[i] += (p <= level)
    assert retained >= 9000
    for row in rejected:
        assert all(abs(x / retained - level) < 0.022 for x, level in zip(row, levels))
    assert 0.4 < conditional_normal(45.013, (45, 47), False) < 0.6
    return {"samples": 30000, "selected": retained, "levels": levels,
            "scalar_error": [x / retained for x in rejected[0]],
            "radial_error": [x / retained for x in rejected[1]]}


if __name__ == "__main__":
    print(json.dumps({"finite_checks": finite_calibration(), "bias": witness(), "gaussian": gaussian_replay()},
                     indent=2, sort_keys=True))
