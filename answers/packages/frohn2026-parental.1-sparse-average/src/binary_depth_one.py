"""Exact integer and half-integral native-LP objectives at depth one."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class DiGraph:
    parents: tuple
    children: tuple

    @classmethod
    def from_arcs(cls, arcs):
        vertex_count = max(max(e) for e in arcs) + 1
        incoming = [list() for _ in range(vertex_count)]
        outgoing = [list() for _ in range(vertex_count)]
        for parent, child in arcs:
            incoming[child].append(parent)
            outgoing[parent].append(child)
        return cls(tuple(map(tuple, incoming)), tuple(map(tuple, outgoing)))

    @property
    def root(self):
        return next(v for v, parents in enumerate(self.parents) if not parents)

    @property
    def leaves(self):
        return tuple(v for v, children in enumerate(self.children) if not children)

    def reachable(self, root):
        seen, stack = {root}, [root]
        while stack:
            for child in self.children[stack.pop()]:
                if child not in seen:
                    stack.append(child)
                    seen.add(child)
        return seen

    def arcs(self):
        return tuple((u, v) for u, children in enumerate(self.children) for v in children)


def accepted_insertions(graph):
    """Yield exactly the accepted ordered pairs and next states at depth one."""
    old_arcs = graph.arcs()
    graph_size = len(graph.parents)
    below = [graph.reachable(v) for v in range(graph_size)]
    for u, pu in enumerate(graph.parents):
        if len(pu) != 1 or len(graph.parents[pu[0]]) == 2:
            continue
        for v, pv in enumerate(graph.parents):
            if u in below[v] or v in graph.children[u]:
                continue
            if len(pv) != 1 or len(graph.parents[pv[0]]) == 2:
                continue
            if any(w != v and len(graph.parents[w]) == 2 for w in graph.children[pv[0]]):
                continue
            # A new reticulation would be above or below an old one.
            if any(len(graph.parents[h]) == 2 and
                   (h in below[v] or u in below[h] or v in below[h])
                   for h in range(graph_size)):
                continue
            x, y = graph_size, graph_size + 1
            retained = tuple(e for e in old_arcs if e not in ((pu[0], u), (pv[0], v)))
            result = DiGraph.from_arcs(retained + ((pu[0], x), (x, u), (pv[0], y),
                                                  (y, v), (x, y)))
            yield (u, v), result


def yule_histories(leaf_count):
    """Every forward history obtained by uniform extant-leaf splits."""
    graphs = [DiGraph.from_arcs(((0, 1), (0, 2)))]
    for _ in range(2, leaf_count):
        next_generation = []
        for t in graphs:
            for leaf in t.leaves:
                x = len(t.parents)
                next_generation.append(DiGraph.from_arcs(t.arcs() + ((leaf, x), (leaf, x+1))))
        graphs = next_generation
    return graphs


def upper_data(graph, labels):
    hybrid_regions = []
    covered = set()
    for h, parents in enumerate(graph.parents):
        if len(parents) != 2:
            continue
        desc = graph.reachable(h)
        assert not desc & covered
        assert all(v == h or len(graph.parents[v]) == 1 for v in desc)
        covered.update(desc)
        states = {state for leaf, state in labels.items() if leaf in desc}
        hybrid_regions.append((parents, states))
    upper_arcs = [(u, v) for u, v in graph.arcs() if u not in covered and v not in covered]
    upper_vertices = set(range(len(graph.parents))) - covered
    upper_labels = {v: s for v, s in labels.items() if v in upper_vertices}
    return upper_vertices, upper_arcs, upper_labels, hybrid_regions


def half_integral_objectives(graph, labels):
    """Return (upper Fitch, integer PPS, native LP), all in half-cost units."""
    upper, arcs, pins, regions = upper_data(graph, labels)
    vertices = sorted(upper - pins.keys())
    fixed = {v: 2 * s for v, s in pins.items()}
    fitch = integer = fractional = float("inf")
    for bins in product(range(3), repeat=len(vertices)):
        a = fixed | dict(zip(vertices, bins, strict=True))
        core = sum(abs(a[u]-a[v]) for u, v in arcs)
        total = core
        for (u, v), states in regions:
            x = a[u] + a[v]
            total += (max(2 - x, 0) if 1 in states else 0)
            total += (max(x - 2, 0) if 0 in states else 0)
        fractional = min(fractional, total)
        if 1 not in bins:
            fitch = min(fitch, core)
            integer = min(integer, total)
    return fitch, integer, fractional


def tree_fitch_score(graph, root, labels):
    score = 0

    def collect(v):
        nonlocal score
        if v in labels:
            return {labels[v]}
        c = tuple(collect(child) for child in graph.children[v])
        if len(c) == 1:
            return c[0]
        left, right = c
        match = left & right
        score += not match
        return match or (left | right)

    collect(root)
    return score


def original_clade_counts(graph):
    result = defaultdict(int)
    for v in range(len(graph.parents)):
        if v != graph.root:
            result[len(graph.reachable(v).intersection(graph.leaves))] += 1
    return result
