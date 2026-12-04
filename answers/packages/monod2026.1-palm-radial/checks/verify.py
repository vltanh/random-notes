"""Verify signed quotient volumes, history sums and radial law checks."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
import math
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from palm import RootedSampler, core_and_tail_logs, tropical_distance
from unrooted import UnrootedSampler, columns_for_splits, gram_determinant, topologies


def histories(parts):
    if len(parts) == 1:
        yield ()
        return
    for i, j in combinations(range(len(parts)), 2):
        parent = tuple(sorted((*parts[i], *parts[j])))
        remainder = tuple(parts[k] for k in range(len(parts)) if k not in (i, j))
        for tail in histories((*remainder, parent)):
            yield ((parts[i], parts[j]), *tail)


def history_checks(stats):
    for n in range(3, 7):
        m = math.comb(n, 2)
        pair_index = tuple(combinations(range(n), 2))
        masses = []
        for choices in histories(tuple((i,) for i in range(n))):
            d = {tuple(sorted((a, b))): i for i, (left, right) in enumerate(choices)
                 for a in left for b in right}
            columns = [tuple(int(d[p] == i) for p in pair_index) for i in range(n - 2)]
            determinant = gram_determinant(columns)
            predicted = Fraction(math.prod(len(a) + len(b) for a, b in choices[:-1]), m)
            assert determinant == predicted
            masses.append(math.sqrt(determinant))
            stats["rooted_gram_determinants_checked"] += 1
        equidistant = RootedSampler(n, measure="euclidean")
        assert math.isclose(math.exp(equidistant.log_cone_mass), sum(masses), rel_tol=1e-10)
        assert len(masses) == math.prod(math.comb(j, 2) for j in range(2, n + 1))
        stats["weighted_history_sums_checked"] += 1


def unrooted_checks(stats):
    rng = random.Random(706)
    for n in range(3, 8):
        trees = tuple(topologies(n))
        assert len(trees) == math.prod(range(1, 2 * n - 4, 2))
        split_sets = set()
        for e in trees:
            pendant, inner = columns_for_splits(e, n)
            split_sets.add(frozenset(inner))
            columns = pendant + inner
            assert len(columns) == 2 * n - 4 and gram_determinant(columns) > 0
            x = [rng.randint(-8, 8) for _ in pendant] + [rng.randint(1, 8) for _ in inner]
            values = [sum(a * b for a, b in zip(line, x, strict=True))
                      for line in zip(*columns, strict=True)]
            norm = max(values) - min(values)
            if norm:
                assert all(abs(a) <= Fraction(3 * norm, 2) for a in x[:len(pendant)])
                assert all(0 <= a <= norm for a in x[len(pendant):])
            stats["unrooted_box_and_gram_checks"] += 1
        assert len(split_sets) == len(trees)


def quadrature_checks(stats):
    for dim in range(1, 7):
        for sigma, power in [(1.2, 1), (0.7, 2), (2.3, 3)]:
            for a in [0.0, 0.3, 3.5]:
                weights = core_and_tail_logs(dim, a, sigma, power)
                mass = sum(math.exp(log_mass) for _, log_mass in weights)
                upper = sigma * 60 ** (1 / power)
                steps = 10000
                width = upper / steps
                # Independently integrate the shifted tail by midpoint quadrature.
                approx = a ** dim / dim + width * sum(
                    (a + (i + 0.5) * width) ** (dim - 1)
                    * math.exp(-(((i + 0.5) * width) / sigma) ** power)
                    for i in range(steps))
                assert math.isclose(mass, approx, rel_tol=8e-6)
                stats["envelope_mass_quadratures"] += 1


def draw_checks(stats):
    for measure in ["gap", "euclidean"]:
        sampler = RootedSampler(4, measure=measure, seed=176)
        count, radii = 12000, []
        balanced = 0
        for _ in range(count):
            d, attempts = sampler.sample()
            assert attempts == 1 and max(d) == 0 and min(d) < 0
            radii.append((-min(d)) ** 2)
            balanced += sum(value < 0 for value in d) == 2
        expect_balanced = 1 / 3 if measure == "gap" else 1 / (1 + math.sqrt(6))
        assert abs(balanced / count - expect_balanced) < 0.025
        assert abs(sum(radii) / count - sampler.dim / 2) < 0.035
        stats["rooted_star_draws"] += count
    center = (-0.2, 0.0, 0.0, 0.0, 0.0, -0.2)
    sampler = RootedSampler(4, measure="euclidean", seed=488)
    for _ in range(500):
        d, attempts = sampler.sample(center, max_attempts=1000)
        assert attempts >= 1 and tropical_distance(d, center) >= 0 and max(d) == 0
        stats["arbitrary_center_draws"] += 1
    sampler = UnrootedSampler(4, seed=427, angular_attempts=20000)
    for _ in range(300):
        d, attempts = sampler.sample(max_attempts=1000)
        sums = sorted([d[0] + d[5], d[1] + d[4], d[2] + d[3]])
        assert attempts == 1 and max(d) == 0
        assert math.isclose(sums[-1], sums[-2], abs_tol=1e-12)
        stats["unrooted_metric_draws"] += 1


if __name__ == "__main__":
    stats = Counter()
    history_checks(stats)
    unrooted_checks(stats)
    quadrature_checks(stats)
    draw_checks(stats)
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
