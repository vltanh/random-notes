"""Exact fixtures for Reichling's bridge and visibility question."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb
from typing import NamedTuple


class Graph(NamedTuple):
    edges: frozenset[tuple[str, str]]
    leaves: tuple[str, ...]


def fixture(split, strict=False):
    arcs = {
        ("rho", "u"), ("rho", "r"), ("u", "c"),
        ("w", "A"), ("w", "B"), ("t", "A"), ("t", "B"),
        ("A", "a"), ("B", "b"),
    }
    if split:
        arcs |= {("u", "v"), ("r", "w"), ("r", "A"), ("r", "B"),
                 ("v", "t"), ("v", "A"), ("v", "B")}
    else:
        arcs |= {("u", "r"), ("r", "v"), ("v", "w"), ("v", "t")}
    if strict:
        arcs.add(("u", "d"))
    return Graph(frozenset(arcs), ("a", "b", "c", "d") if strict else ("a", "b", "c"))


def reachable(start, adjacency, forbidden=None, removed=None):
    seen = set()
    todo = [start]
    while todo:
        v = todo.pop()
        if v == forbidden or v in seen:
            continue
        seen.add(v)
        for w in adjacency[v]:
            if removed is None or frozenset((v, w)) != removed:
                todo.append(w)
    return seen


def inspect(graph):
    children = defaultdict(set)
    parents = defaultdict(set)
    neighbors = defaultdict(set)
    vertices = set(graph.leaves)
    for u, v in graph.edges:
        vertices.update((u, v))
        children[u].add(v)
        parents[v].add(u)
        neighbors[u].add(v)
        neighbors[v].add(u)
    roots = [v for v in vertices if not parents[v]]
    assert len(roots) == 1
    root, = roots
    assert set(graph.leaves) == {v for v in vertices if not children[v]}
    retic = {v for v in vertices if len(parents[v]) >= 2}
    assert all(len(children[v]) == 1 for v in retic)
    assert all(not (children[v] & retic) for v in retic)
    assert all(len(children[v]) != 1 for v in vertices - retic)
    assert not (retic & set(graph.leaves))

    left = {v: len(parents[v]) for v in vertices}
    queue = deque([root])
    order = []
    while queue:
        v = queue.popleft()
        order.append(v)
        for w in children[v]:
            left[w] -= 1
            if left[w] == 0:
                queue.append(w)
    assert len(order) == len(vertices)
    q = {}
    for v in reversed(order):
        q[v] = tuple(sum(q[w][i] for w in children[v])
                     for i in range(len(graph.leaves))) if children[v] else tuple(
                         int(v == a) for a in graph.leaves)

    bridges = {v for u, v in graph.edges if len(reachable(
        root, neighbors, removed=frozenset((u, v)))) < len(vertices)}
    stable = {r: set(graph.leaves) - reachable(root, children, forbidden=r) for r in retic}
    tree_children = {v: children[v] - retic for v in vertices - retic}
    srv = all(reachable(next(iter(children[r])), tree_children) & bridges for r in retic)
    degrees = Counter((len(parents[v]), len(children[v])) for v in vertices)
    return {
        "mu": Counter(q.values()),
        "root": q[root],
        "bridges": {q[v] for v in bridges},
        "stable": {q[v]: stable[v] for v in retic},
        "indegree": {q[v]: len(parents[v]) for v in retic},
        "vertices": q, "srv": srv, "degrees": degrees,
    }


def strict_smaller(v, w):
    return v != w and all(a <= b for a, b in zip(v, w))


def decode(profiles, reticulations, leaves):
    """Recover the annotations from leaf-path counts and supplied reticulation profiles."""
    qroot = max(profiles, key=sum)
    degrees, stable = {}, {}
    for q in sorted(reticulations, key=sum, reverse=True):
        ratio, a = min((Fraction(qroot[i], x), i) for i, x in enumerate(q) if x)
        ancestor = sum(degrees[r] * Fraction(r[a], q[a])
                       for r in degrees if strict_smaller(q, r))
        d = ratio - 1 - ancestor
        assert d >= 1 and d.denominator == 1
        degrees[q] = int(d)
        stable[q] = {name for i, name in enumerate(leaves) if q[i] and qroot[i] == ratio * q[i]}
    bridges = set()
    for q in profiles:
        if q == qroot or profiles[q] - int(q in degrees) != 1:
            continue
        tests = tuple(int(q[i] > 0) + sum(d * v[i] for v, d in degrees.items()
                                          if strict_smaller(v, q))
                      for i in range(len(leaves)))
        if tests == q:
            bridges.add(q)
    return bridges, stable, {v: d + 1 for v, d in degrees.items()}


def check_decoding(graph, props):
    assert decode(props["mu"], set(props["stable"]), graph.leaves) == (
        props["bridges"], props["stable"], props["indegree"]
    )


def combine(bits):
    if len(bits) == 1:
        return fixture(bits[0])
    edges, leaves = set(), []
    for i, bit in enumerate(bits):
        graph = fixture(bit)
        edges.add(("rho", f"{i}/rho"))
        edges.update((f"{i}/{u}", f"{i}/{v}") for u, v in graph.edges)
        leaves.extend(f"{i}/{a}" for a in graph.leaves)
    return Graph(frozenset(edges), tuple(leaves))


def check_counterexamples():
    for strict in (False, True):
        g, h = fixture(False, strict), fixture(True, strict)
        a, b = inspect(g), inspect(h)
        assert a["srv"] and b["srv"] and a["vertices"] == b["vertices"]
        q = a["vertices"]["v"]
        assert a["bridges"] - b["bridges"] == {q}
        assert not (b["bridges"] - a["bridges"])
        assert a["stable"][q] == {"a", "b"} and q not in b["stable"]
        check_decoding(g, a)
        check_decoding(h, b)
    total = 0
    for k in range(1, 6):
        profiles, annotations, degrees = set(), set(), defaultdict(set)
        for bits in product((False, True), repeat=k):
            graph = combine(bits)
            v = inspect(graph)
            assert v["srv"]
            profiles.add(frozenset(v["mu"].items()))
            annotations.add(frozenset(v["bridges"]))
            degrees[sum(bits)].add(frozenset(v["degrees"].items()))
            check_decoding(graph, v)
            total += 1
        assert len(profiles) == 1 and len(annotations) == 2**k
        assert all(len(degrees[i]) == 1 for i in range(k + 1))
        assert sum(comb(k, i) for i in degrees) == 2**k
    print(f"Verified the three-leaf and strictly nonbinary four-leaf pairs and {total} product graphs.")


def enumerate_graphs(size, leaf_count):
    names = tuple(map(str, range(size)))
    leaf_start = size - leaf_count
    leaves = names[leaf_start:]
    indeg, outdeg = [0] * size, [0] * size
    edges = []

    def visit(i):
        if i == size:
            if all(outdeg[j] == 1 if indeg[j] > 1 else outdeg[j] >= 2
                   for j in range(leaf_start)):
                yield Graph(frozenset(edges), leaves)
            return
        candidates = [j for j in range(min(i, leaf_start)) if indeg[j] < 2 or outdeg[j] == 0]
        for k in range(1, (1 if i >= leaf_start else len(candidates)) + 1):
            for parents in combinations(candidates, k):
                if k > 1 and any(indeg[j] > 1 for j in parents):
                    continue
                indeg[i] = k
                for j in parents:
                    outdeg[j] += 1
                    edges.append((names[j], names[i]))
                yield from visit(i + 1)
                for j in parents:
                    outdeg[j] -= 1
                    edges.pop()

    if size == 1 and leaf_count == 1:
        yield Graph(frozenset(), names)
    elif leaf_start > 0:
        yield from visit(1)


def check_small():
    seen = {}
    count = Counter()
    for leaf_count in (1, 2):
        for size in range(leaf_count, 10):
            for graph in enumerate_graphs(size, leaf_count):
                props = inspect(graph)
                if not props["srv"]:
                    continue
                count[leaf_count] += 1
                q = props["mu"]
                unit = [tuple(int(i == a) for i in range(leaf_count)) for a in range(leaf_count)]
                assert props["bridges"] == set(unit if leaf_count == 2 else [])
                identified = set()
                for a in range(leaf_count):
                    q_a = [v for v in q if q[v] == 2 and v[a] > 0]
                    if q_a:
                        identified.add(min(q_a, key=sum))
                assert identified == set(props["stable"])
                signature = frozenset(q.items())
                record = (props["bridges"], props["stable"], props["indegree"])
                assert seen.setdefault(signature, record) == record
                check_decoding(graph, props)
    print("Independently enumerated all topological orderings through 9 vertices:", dict(count))


if __name__ == "__main__":
    check_counterexamples()
    check_small()
