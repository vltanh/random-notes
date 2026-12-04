"""Optimize rooted-triple and unrooted-quartet scores over level-1 switchings."""

from dataclasses import dataclass
from fractions import Fraction
from math import comb


class TreeQueries:
    """Binary-lifting queries on a rooted tree, with arbitrary unused leaves."""

    def __init__(self, parent, labels):
        roots = [v for v, u in parent.items() if u is None]
        if len(roots) != 1:
            raise ValueError("one root is required")
        root, = roots
        children = {v: [] for v in parent}
        for v, u in parent.items():
            if u is not None:
                children[u].append(v)
        order = [root]
        self.depth = {root: 0}
        for v in order:
            for child in children[v]:
                self.depth[child] = self.depth[v] + 1
                order.append(child)
        if len(order) != len(parent):
            raise ValueError("root connectivity and acyclicity are required")
        self.up = [{v: u if u is not None else v for v, u in parent.items()}]
        for _ in range(1, len(parent).bit_length()):
            last = self.up[-1]
            self.up.append({v: last[last[v]] for v in last})
        self.labels = labels

    def lca(self, a, b):
        da, db = self.depth[a], self.depth[b]
        if da > db:
            a, b, da, db = b, a, db, da
        for bit, jump in enumerate(self.up):
            if (db - da) & (1 << bit):
                b = jump[b]
        if a == b:
            return a
        for jump in reversed(self.up):
            if jump[a] != jump[b]:
                a, b = jump[a], jump[b]
        return self.up[0][a]

    def distance(self, a, b):
        return self.depth[a] + self.depth[b] - 2 * self.depth[self.lca(a, b)]

    def median(self, a, b, c):
        return max((self.lca(a, b), self.lca(a, c), self.lca(b, c)),
                   key=self.depth.__getitem__)

    def signature(self, query):
        nodes = tuple(self.labels[s] for s in query)
        if len(nodes) == 3:
            a, b, c = nodes
            values = [-self.depth[self.lca(x, y)] for x, y in ((a, b), (a, c), (b, c))]
        else:
            a, b, c, d = nodes
            values = [self.distance(a, b) + self.distance(c, d),
                      self.distance(a, c) + self.distance(b, d),
                      self.distance(a, d) + self.distance(b, c)]
        best = min(values)
        return values.index(best) if values.count(best) == 1 else None


def bridge_components(graph, root):
    """Return bridge-connected components of a simple undirected graph."""
    depth, low, parent = {root: 0}, {root: 0}, {root: None}
    bridges = set()
    stack = [(root, iter(graph[root]))]
    while stack:
        u, neighbors = stack[-1]
        v = next(neighbors, None)
        if v is None:
            stack.pop()
            p = parent[u]
            if p is not None:
                if low[u] > depth[p]:
                    bridges.add(frozenset((p, u)))
                low[p] = min(low[p], low[u])
        elif v not in depth:
            parent[v] = u
            depth[v] = low[v] = depth[u] + 1
            stack.append((v, iter(graph[v])))
        elif v != parent[u]:
            low[u] = min(low[u], depth[v])
    if len(depth) != len(graph):
        raise ValueError("connected network required")

    ids = {}
    for u in graph:
        if u in ids:
            continue
        work = [u]
        ids[u] = u
        for v in work:
            for w in graph[v]:
                if w not in ids and frozenset((v, w)) not in bridges:
                    ids[w] = u
                    work.append(w)
    return ids


def switching(parents, chosen):
    """The rooted tree before suppressing unlabeled vertices or pruning."""
    return {v: options[chosen.get(v, 0)] if options else None
            for v, options in parents.items()}


@dataclass(frozen=True)
class Profile:
    blob_choice: object
    first: object
    second: object


def compile_profiles(parents, labels, queries):
    """Return a constant or one-switch profile for every given query.

    Nodes are distinct nonnegative integers. Labels map taxa to unique leaf
    nodes. The caller supplies a rooted binary level-1 network.
    """
    baseline_parent = switching(parents, {})
    baseline = TreeQueries(baseline_parent, labels)
    root = next(v for v in baseline_parent if baseline_parent[v] is None)
    undirected = {v: [] for v in parents}
    for v, options in parents.items():
        for u in options:
            undirected[u].append(v)
            undirected[v].append(u)
    blocks = bridge_components(undirected, root)
    block_parent = {blocks[root]: None}
    for v, u in baseline_parent.items():
        if u is not None and blocks[v] != blocks[u]:
            block_parent[blocks[v]] = blocks[u]
    block_tips = {label: blocks[v] for label, v in labels.items()}
    backbone = TreeQueries(block_parent, block_tips)
    active = {}
    for v, options in parents.items():
        if len(options) == 2:
            block = blocks[v]
            if block in active:
                raise ValueError("each nontrivial blob must have one reticulation")
            active[block] = v
    flipped = {}
    profiles = {}
    for query in queries:
        if len(query) not in (3, 4) or len(set(query)) != len(query):
            raise ValueError("a query must contain three or four distinct taxa")
        first = baseline.signature(query)
        if backbone.signature(query) is not None:
            profiles[query] = Profile(None, first, first)
            continue
        a, b, c = (block_tips[label] for label in query[:3])
        # The median is the single unresolved center in either restriction.
        center = backbone.median(a, b, c)
        v = active.get(center)
        if v is None:
            profiles[query] = Profile(None, first, first)
            continue
        if v not in flipped:
            flipped[v] = TreeQueries(switching(parents, {v: 1}), labels)
        second = flipped[v].signature(query)
        profiles[query] = Profile(v if first != second else None, first, second)
    return profiles


@dataclass
class Assignment:
    score: object
    choices: dict
    forced_extra_cost: dict


def optimize(profiles, costs, reticulations):
    """Return the exact cost, allowed states at each gate and forcing costs."""
    base = 0
    local = {v: [0, 0] for v in reticulations}
    for query, cost in costs.items():
        profile = profiles[query]
        if profile.blob_choice is None:
            base += cost[profile.first]
        else:
            values = local[profile.blob_choice]
            values[0] += cost[profile.first]
            values[1] += cost[profile.second]
    best = {v: min(values) for v, values in local.items()}
    excess = {v: tuple(cost - best[v] for cost in values) for v, values in local.items()}
    choices = {v: tuple(i for i, delta in enumerate(value) if delta == 0)
               for v, value in excess.items()}
    return Assignment(base + sum(best.values()), choices, excess)


def binomial_upper(success, other):
    """Exact tail under equality given the sum of the two category counts."""
    n = success + other
    return Fraction(sum(comb(n, j) for j in range(success, n + 1)), 1 << n)


def switch_support(left, right, third):
    """Intersection-union p-value for both guiding types exceeding the third."""
    return max(binomial_upper(left, third), binomial_upper(right, third))
