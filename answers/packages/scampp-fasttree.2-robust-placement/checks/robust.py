"""Sharp worst-case expected-distance summaries for weighted tree placements."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


@dataclass(frozen=True, order=True)
class Point:
    """At vertex u when u == v, otherwise distance offset from u on edge uv."""

    u: int
    v: int
    offset: Fraction = Fraction(0)


def vertex(u):
    return Point(u, u)


class MetricTree:
    def __init__(self, links, *, lone_vertex=0):
        self.adj = {}
        for a, b, length in links:
            if a == b or length < 0 or a in self.adj.get(b, {}):
                raise ValueError('tree edges must be distinct with nonnegative lengths')
            self.adj.setdefault(a, {})[b] = Fraction(length)
            self.adj.setdefault(b, {})[a] = Fraction(length)
        if not self.adj:
            self.adj[lone_vertex] = {}
        if len(self.walk(next(iter(self.adj)))[0]) != len(self.adj):
            raise ValueError('disconnected tree')

    def walk(self, start):
        todo = [start]
        previous = {start: None}
        distance = {start: Fraction(0)}
        order = []
        while todo:
            u = todo.pop()
            order.append(u)
            for v, length in self.adj[u].items():
                if v == previous[u]:
                    continue
                if v in previous:
                    raise ValueError('cycle in the supplied graph')
                previous[v] = u
                distance[v] = distance[u] + length
                todo.append(v)
        return order, previous, distance

    def at_distance(self, a, b, distance):
        length = self.adj[a][b]
        if distance == 0:
            return vertex(a)
        if distance == length:
            return vertex(b)
        if a > b:
            return Point(b, a, length - distance)
        return Point(a, b, distance)

    def midpoint(self, a, b):
        _, previous, distance = self.walk(a)
        half = distance[b] / 2
        u = b
        while distance[u] > half:
            v = previous[u]
            if distance[v] <= half:
                return self.at_distance(v, u, half - distance[v])
            u = v
        return vertex(u)

    def point_dist(self, point, distances):
        if point.u == point.v:
            return distances[point.u]
        length = self.adj[point.u][point.v]
        return min(distances[point.u] + point.offset, distances[point.v] + length - point.offset)

    def split(self, p):
        """Return a fresh tree with p represented as a vertex, if necessary."""
        if p.u == p.v:
            return self, p.u
        middle = max(self.adj) + 1
        length = self.adj[p.u][p.v]
        links = [(a, b, w) for a, neighbors in self.adj.items()
                 for b, w in neighbors.items() if a < b and (a, b) != (p.u, p.v)]
        links.extend(((p.u, middle, p.offset), (middle, p.v, length - p.offset)))
        return MetricTree(links), middle


def mass_profile(tree, root, weights):
    order, previous, _ = tree.walk(root)
    mass = {v: weights.get(v, 0) for v in order}
    for v in reversed(order[1:]):
        mass[previous[v]] += mass[v]
    return previous, mass


def median_near_root(tree, root, weights):
    previous, mass = mass_profile(tree, root, weights)
    half = mass[root] / 2
    u = root
    while True:
        heavy = [v for v in tree.adj[u] if previous[v] == u and mass[v] > half]
        if not heavy:
            return u
        u, = heavy


@dataclass(frozen=True)
class RobustResult:
    center: Point
    diameter: Fraction
    representative: Point
    lower_risk: Fraction
    upper_risk: Fraction
    transitions: tuple


def uncapped(tree, known, residual, possible=None):
    """Minimax point for one omitted mass with the specified allowed vertices.

    `known` is the original-scale weight on each already subdivided point.
    If `possible` is omitted, hidden mass may use the entire continuous tree.
    A restricted support edge can be represented by its endpoints for the
    upper risk and minimax point. The lower risk records the stated support,
    using whole-tree geometry or an explicitly supplied finite vertex set.
    """
    residual = Fraction(residual)
    known = {i: Fraction(w) for i, w in known.items()}
    if not 0 <= residual <= 1 or sum(known.values()) + residual != 1 or any(
            w < 0 or i not in tree.adj for i, w in known.items()):
        raise ValueError('known weights and missing mass must form a unit probability budget')
    support = tuple(tree.adj if possible is None else possible)
    if not support or any(u not in tree.adj for u in support):
        raise ValueError('missing support must contain vertices of the tree')
    _, _, d0 = tree.walk(support[0])
    a = max(support, key=lambda i: (d0[i], i))
    _, _, da = tree.walk(a)
    b = max(support, key=lambda i: (da[i], i))
    diameter = da[b]
    center = tree.midpoint(a, b)
    augmented, root = tree.split(center)
    weighted = dict(known)
    weighted[root] = weighted.get(root, 0) + residual
    optimum = median_near_root(augmented, root, weighted)
    representative = center if optimum == root else vertex(optimum)
    _, _, distances = augmented.walk(optimum)
    fixed_risk = sum(w * distances[i] for i, w in known.items())
    lower = fixed_risk
    if possible is not None:
        lower += residual * min(distances[i] for i in support)
    upper = fixed_risk + residual * max(distances[i] for i in support)

    # Uncertainty path as rho varies with a fixed conditional reported law.
    critical = []
    reported_mass = 1 - residual
    if reported_mass:
        previous, masses = mass_profile(augmented, root, known)
        u = root
        while True:
            heavy = [v for v in augmented.adj[u] if previous[v] == u
                     and 2 * masses[v] > reported_mass]
            if not heavy:
                break
            v, = heavy
            parent_point = center if u == root else vertex(u)
            critical.append((parent_point, vertex(v), 1 - reported_mass / (2 * masses[v])))
            u = v
    return RobustResult(center, diameter, representative, lower, upper, tuple(critical))


def capped(tree, known, residual, groups):
    """Exactly minimize worst risk with a separate mass cap per omitted group."""
    known = {i: Fraction(w) for i, w in known.items()}
    residual = Fraction(residual)
    groups = tuple((tuple(endpoints), Fraction(cap)) for endpoints, cap in groups)
    if not 0 <= residual <= 1 or sum(known.values()) + residual != 1 or any(
            w < 0 or i not in tree.adj for i, w in known.items()):
        raise ValueError('known weights and missing mass must form a unit probability budget')
    if any(not e or cap < 0 or any(i not in tree.adj for i in e) for e, cap in groups):
        raise ValueError('every cap must be nonnegative and every group support nonempty')
    if sum(cap for _, cap in groups) < residual:
        raise ValueError('group caps cannot supply the missing mass')
    endpoints = sorted({i for group, _ in groups for i in group})
    distances = {i: tree.walk(i)[2] for i in set(endpoints) | known.keys()}
    candidates = {vertex(i) for i in tree.adj}
    candidates.update(tree.midpoint(a, b) for a, b in combinations(endpoints, 2))

    def score(point):
        loss = sum(w * tree.point_dist(point, distances[i]) for i, w in known.items())
        ranked = [(max(tree.point_dist(point, distances[i]) for i in endpoint), cap)
                  for endpoint, cap in groups]
        left = residual
        for distance, cap in sorted(ranked, reverse=True):
            use = min(left, cap)
            loss += use * distance
            left -= use
            if not left:
                break
        return loss

    optimum = min(candidates, key=lambda p: (score(p), p))
    return optimum, score(optimum), len(candidates)


def region_bounds(reported_mass, residual, groups, inside):
    """Sharp regional weight interval for finite possible locations per group."""
    cap_in = sum(cap for support, cap in groups if any(u in inside for u in support))
    cap_out = sum(cap for support, cap in groups if any(u not in inside for u in support))
    return reported_mass + max(0, residual - cap_out), reported_mass + min(residual, cap_in)
