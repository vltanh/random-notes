"""Exact angular sampler for the full unrooted pair-distance quotient."""
from fractions import Fraction
from itertools import combinations
import math

from palm import RadialSampler, checked_center, choose, gauge


def edge(a, b):
    return min(a, b), max(a, b)


def topologies(n):
    """Generate each binary labeled unrooted topology once."""
    if n == 3:
        yield ((-1, 0), (-1, 1), (-1, 2))
        return
    v, leaf = -(n - 2), n - 1
    for old in topologies(n - 1):
        for split in old:
            a, b = split
            yield tuple(sorted([e for e in old if e != split] +
                               [edge(v, a), edge(v, b), edge(v, leaf)]))


def columns_for_splits(topology, n):
    pairs = tuple(combinations(range(n), 2))
    pendant = [tuple(int(i in p) for p in pairs) for i in range(n - 1)]
    adjacent = {v: set() for e in topology for v in e}
    for a, b in topology:
        adjacent[a].add(b)
        adjacent[b].add(a)
    inner = []
    for a, b in topology:
        if b >= 0:
            continue
        queue, seen = [a], {a, b}
        for v in queue:
            for child in adjacent[v] - seen:
                seen.add(child)
                queue.append(child)
        side = set(queue)
        inner.append(tuple(int((i in side) != (j in side)) for i, j in pairs))
    return pendant, inner


def gram_determinant(columns):
    """Exact quotient Gram determinant over the rational numbers."""
    m = len(columns[0])
    sums = list(map(sum, columns))
    g = [[Fraction(sum(a * b for a, b in zip(u, v, strict=True)))
          - Fraction(sums[i] * sums[j], m)
          for j, v in enumerate(columns)] for i, u in enumerate(columns)]
    determinant = Fraction(1)
    for j, row in enumerate(g):
        pivot = row[j]
        determinant *= pivot
        for i in range(j + 1, len(g)):
            ratio = g[i][j] / pivot
            for k in range(j + 1, len(g)):
                g[i][k] -= ratio * row[k]
    return determinant


class UnrootedSampler(RadialSampler):
    """Full unrooted tree metrics modulo a global shift, with Euclidean volume."""

    def __init__(self, n, sigma=1.0, power=2.0, seed=None, angular_attempts=None):
        if n < 3:
            raise ValueError("at least three leaves are required")
        super().__init__(2 * n - 4, sigma, power, seed)
        self.n = n
        self.angular_attempts = angular_attempts
        self.pairs = tuple(combinations(range(n), 2))
        self.designs, self.log_weight = [], []
        for topology in topologies(n):
            pendant, inner = columns_for_splits(topology, n)
            columns = pendant + inner
            determinant = gram_determinant(columns)
            self.designs.append(tuple(zip(*columns, strict=True)))
            self.log_weight.append(0.5 * (math.log(determinant.numerator)
                                           - math.log(determinant.denominator)))

    def radial_shape(self, radius):
        attempts = 0
        while self.angular_attempts is None or attempts < self.angular_attempts:
            attempts += 1
            design = self.designs[choose(self.log_weight, self.rng)]
            x = [self.rng.uniform(-1.5, 1.5) for _ in range(self.n - 1)]
            x.extend(self.rng.random() for _ in range(self.n - 3))
            values = tuple(sum(a * b for a, b in zip(line, x, strict=True)) for line in design)
            norm = max(values) - min(values)
            if 0 < norm <= 1:
                return tuple(radius * y / norm for y in gauge(values))
        raise RuntimeError("angular rejection budget exhausted")

    def sample(self, center=None, max_attempts=None):
        if center is not None:
            center = checked_center(center, self.n)
            d = dict(zip(self.pairs, center, strict=True))
            for a, b, c, e in combinations(range(self.n), 4):
                sums = sorted((d[a, b] + d[c, e], d[a, c] + d[b, e], d[a, e] + d[b, c]))
                if not math.isclose(sums[-1], sums[-2], abs_tol=1e-12):
                    raise ValueError("center must satisfy the four-point condition")
        return super().sample(center, max_attempts)
