"""A pair of stack-free semi-binary orchard networks with identical path counts."""

from collections import Counter
from functools import lru_cache

LEAVES = tuple("abcdefg")
COMMON = {
    "root": ("sL", "sR"),
    "sL": ("u", "sAC"),
    "sR": ("pXY", "sXY"),
    "sAC": ("pA", "pC"),
    "sXY": ("pX", "pY"),
    "pA": ("d", "A"),
    "pC": ("e", "C"),
    "pXY": ("X", "Y"),
    "pX": ("f", "X"),
    "pY": ("g", "Y"),
    "X": ("x",),
    "Y": ("y",),
    "x": ("A", "B"),
    "y": ("B", "C"),
    "A": ("a",),
    "B": ("b",),
    "C": ("c",),
    **{leaf: () for leaf in LEAVES},
}
LEFT = {**COMMON, "u": ("X", "C")}
RIGHT = {**COMMON, "u": ("A", "Y")}
LEFT_SEQUENCE = (
    ("a", "d"), ("c", "e"), ("b", "a"), ("c", "b"), ("a", "c"),
    ("b", "g"), ("a", "b"), ("e", "d"), ("c", "d"), ("a", "f"),
    ("g", "f"), ("b", "f"), ("d", "f"),
)
SWAP = str.maketrans("abcdefg", "cbaedgf")
RIGHT_SEQUENCE = tuple(tuple(leaf.translate(SWAP) for leaf in pair) for pair in LEFT_SEQUENCE)


def incoming(graph):
    parents = {v: [] for v in graph}
    for v, children in graph.items():
        for child in children:
            parents[child].append(v)
    return parents


def validate_network(graph, leaves):
    """Check the source's degree, incidence and DAG conditions."""
    parents = incoming(graph)
    roots = [v for v, p in parents.items() if not p]
    root, = roots
    order = [root]
    remaining = {v: len(p) for v, p in parents.items()}
    for v in order:
        assert len(graph[v]) == len(set(graph[v]))
        for child in graph[v]:
            remaining[child] -= 1
            if remaining[child] == 0:
                order.append(child)
    assert len(order) == len(graph)
    assert {v for v, children in graph.items() if not children} == set(leaves)
    for v, children in graph.items():
        if v == root:
            assert len(children) == (2 if len(graph) > 1 else 0)
        elif v in leaves:
            assert len(parents[v]) == 1
        elif len(parents[v]) == 1:
            assert len(children) == 2
        else:
            assert len(parents[v]) >= 2 and len(children) == 1
            assert len(parents[children[0]]) == 1


def path_vectors(graph, leaves):
    @lru_cache(None)
    def profile(v):
        if not graph[v]:
            return tuple(int(v == leaf) for leaf in leaves)
        return tuple(map(sum, zip(*(profile(child) for child in graph[v]))))

    return {v: profile(v) for v in graph}


def reduce(graph, first, second):
    """Apply the ordered cherry or reticulate-cherry reduction."""
    g = {v: set(out) for v, out in graph.items()}
    inc = incoming(g)
    assert not g[first] and not g[second] and first != second
    pa, = inc[first]
    pb, = inc[second]
    if pa == pb:
        del g[first]
        g[pa].remove(first)
    else:
        assert len(inc[pa]) >= 2 and g[pa] == {first}
        assert len(inc[pb]) <= 1 and g[pb] == {pa, second}
        g[pb].remove(pa)
    for v in (pa,) if pa == pb else (pb, pa):
        inc = incoming(g)
        if len(inc[v]) <= 1 and len(g[v]) == 1:
            descendant, = g.pop(v)
            for u in inc[v]:
                g[u].remove(v)
                g[u].add(descendant)
    return {v: tuple(sorted(out)) for v, out in g.items()}


def check(left, right, labels, left_sequence, right_sequence):
    for graph, sequence in ((left, left_sequence), (right, right_sequence)):
        leaves = set(labels)
        validate_network(graph, leaves)
        for step in sequence:
            graph = reduce(graph, *step)
            leaves.intersection_update(graph)
            validate_network(graph, leaves)
        assert len(graph) == 1 and len(leaves) == 1
    first, second = (path_vectors(network, labels) for network in (left, right))
    assert first == second
    assert Counter(first.values()) == Counter(second.values())
    pl, pr = incoming(left), incoming(right)
    assert len(pl[pl["a"][0]]) == 2
    assert len(pr[pr["a"][0]]) == 3
    return first


def grow_leaf(graph, leaf, stem, new_label):
    """Replace a leaf with a cherry while retaining the old leaf's label."""
    parent, = incoming(graph)[leaf]
    grown = dict(graph)
    grown[parent] = tuple(stem if x == leaf else x for x in graph[parent])
    grown[stem] = (leaf, new_label)
    grown[new_label] = ()
    return grown
