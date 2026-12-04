"""Exact checks of the cut, uniqueness, and exchangeability formulas."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from star import (component_partition, half_slope, nonunique_at_star, star_test,
                  summarize, within_pairs)


def subsets(values):
    for size in range(len(values) + 1):
        yield from map(frozenset, combinations(values, size))


def partitions(values):
    if not values:
        yield ()
        return
    for size in range(len(values)):
        for more in combinations(values[1:], size):
            block = (values[0], *more)
            for rest in partitions(tuple(x for x in values if x not in block)):
                yield block, *rest


def random_ultrametric(n, rng):
    clusters = [(i,) for i in range(n)]
    heights = sorted(rng.randrange(-6, 1) for _ in range(n - 2)) + [0]
    d = {}
    for height in heights:
        i, j = sorted(rng.sample(range(len(clusters)), 2), reverse=True)
        left, right = clusters.pop(i), clusters.pop(j)
        clusters.append((*left, *right))
        for a in left:
            for b in right:
                d[min(a, b), max(a, b)] = height
    return tuple(d[p] for p in combinations(range(n), 2))


def evaluate(sample, weights, direction, t):
    value = 0
    for x, w in zip(sample, weights, strict=True):
        delta = [t * u - v for u, v in zip(direction, x, strict=True)]
        value += w * (max(delta) - min(delta)) ** 2
    return value


def deterministic(n, sample, weights, stats):
    edges = tuple(combinations(range(n), 2))
    observations = [summarize(n, x, w) for x, w in zip(sample, weights, strict=True)]
    ambient_margin = min(half_slope(observations, w) for w in subsets(edges))
    options = [within_pairs(p) for p in partitions(tuple(range(n))) if 1 < len(p) < n]
    rooted_margin = min(half_slope(observations, w) for w in options)
    actual, proof, slope = star_test(n, observations)
    assert (ambient_margin == 0) == (rooted_margin >= 0) == actual
    stats["optimality_checks"] += 1
    if not actual:
        assert slope < 0 and 1 < len(proof) < n
        stats["descending_certificates"] += 1
    else:
        found = nonunique_at_star(n, observations)
        flat = {w for w in options if
                all(o.mass == 0 or (o.weighted_radius > 0 and
                                   bool(o.maximum & w) == (o.minimum <= w))
                    for o in observations)}
        assert bool(flat) == (found is not None)
        if found is not None:
            assert within_pairs(found) in flat
            stats["flat_certificates"] += 1
        stats["uniqueness_checks"] += 1

    zero = (0,) * len(edges)
    initial = evaluate(sample, weights, zero, Fraction(0))
    step = Fraction(1, 100)
    selected = options[:min(10, len(options))]
    for within in selected:
        direction = tuple(-int(p in within) for p in edges)
        on_ray = evaluate(sample, weights, direction, step)
        coefficients = [bool(o.maximum & within) - (o.minimum <= within)
                        for o in observations]
        predicted = (initial + 2 * step * half_slope(observations, within)
                     + step ** 2 * sum(w * c ** 2 for w, c in zip(weights, coefficients, strict=True)))
        assert predicted == on_ray
        stats["exact_quadratic_ray_checks"] += 1


def exchangeable_check(n, sample, rng, stats):
    edges = tuple(combinations(range(n), 2))
    d = dict(zip(edges, sample, strict=True))
    radius = max(sample) - min(sample)
    total = 0
    observations = []
    for perm in permutations(range(n)):
        transformed = (d[tuple(sorted((perm[i], perm[j])))] for i, j in edges)
        observations.append(summarize(n, transformed))
        total += radius

    proper = (list(subsets(edges))[1:-1] if n <= 4 else
              [frozenset(rng.sample(edges, rng.randint(1, len(edges) - 1)))
               for _ in range(40)])
    for within in proper:
        assert half_slope(observations, within) >= Fraction(total, 2 * len(edges))
        assert half_slope(observations, within_pairs(component_partition(n, within))) <= (
            half_slope(observations, within))
        stats["exchangeable_margin_checks"] += 1


if __name__ == "__main__":
    counts = Counter()
    rng = random.Random(202602)
    folder = Path(__file__).resolve().parents[1] / "examples"
    for name in sorted(folder.glob("*.json")):
        spec = json.loads(name.read_text())
        deterministic(spec["leaves"], [tuple(item["coordinates"]) for item in spec["observations"]],
                      [item.get("weight", 1) for item in spec["observations"]], counts)
    for n in range(3, 6):
        for i in range(75):
            count = rng.randint(1, 9)
            sample = [random_ultrametric(n, rng) for _ in range(count)]
            weights = [Fraction(rng.randint(1, 6), rng.randint(1, 6)) for _ in sample]
            deterministic(n, sample, weights, counts)
        for _ in range(8):
            exchangeable_check(n, random_ultrametric(n, rng), rng, counts)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
