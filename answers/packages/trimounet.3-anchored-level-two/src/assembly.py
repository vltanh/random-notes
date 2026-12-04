"""Adaptive reconstruction of a known simple level-2 generator from anchored markers."""

from collections import Counter, defaultdict
from functools import cmp_to_key
from itertools import combinations, permutations, product


class IncompleteMarker(ValueError):
    """No compatible induced subnetwork was supplied for a requested marker."""


GENERATORS = {
    "2a": ((("r", "p"), ("r", "u"), ("p", "u"), ("p", "v"), ("u", "v")), ("v",)),
    "2b": ((("r", "p"), ("r", "v"), ("p", "q"), ("p", "u"), ("q", "u"), ("q", "v")), ("u", "v")),
    "2c": ((("r", "p"), ("r", "q"), ("p", "u"), ("p", "v"), ("q", "u"), ("q", "v")), ("u", "v")),
    "2d": ((("r", "p"), ("r", "v"), ("p", "u"), ("p", "u"), ("u", "v")), ("v",)),
}


def build(kind, sinks, words):
    """Expand each generator arc to its ordered labeled side, top to bottom."""
    arcs, terminal = GENERATORS[kind]
    graph = {("core", v): set() for arc in arcs for v in arc}
    for side, (a, b) in enumerate(arcs):
        previous = ("core", a)
        for rank, label in enumerate(words[side]):
            child = ("insert", side, rank)
            graph[previous].add(child)
            graph[child] = {label}
            graph[label] = set()
            previous = child
        graph[previous].add(("core", b))
    for v, label in zip(terminal, sinks):
        graph[("core", v)].add(label)
        graph[label] = set()
    return graph


def incoming(graph):
    parents = {v: set() for v in graph}
    for v, children in graph.items():
        for u in children:
            parents[u].add(v)
    return parents


def restrict(graph, labels, selected):
    """The rooted lowest-stable-ancestor restriction of the 2022 source."""
    parents = incoming(graph)
    root, = (v for v in graph if not parents[v])
    order = [root]
    seen = {v: len(inc) for v, inc in parents.items()}
    dominators = {root: {root}}
    ancestors = {root: {root}}
    for v in order:
        for u in graph[v]:
            seen[u] -= 1
            if seen[u] == 0:
                order.append(u)
                dominators[u] = {u} | set.intersection(*(dominators[t] for t in parents[u]))
                ancestors[u] = {u} | set.union(*(ancestors[t] for t in parents[u]))
    stable = set.intersection(*(dominators[t] for t in selected))
    stop = next(v for v in reversed(order) if v in stable)
    above_tips = set.union(*(ancestors[t] for t in selected))
    keep = {v for v in above_tips if stop in ancestors[v]}
    induced = {v: set(graph[v]) & keep for v in keep}
    while True:
        parents = incoming(induced)
        v = next((u for u in induced if len(parents[u]) == len(induced[u]) == 1), None)
        if v is None:
            break
        parent, = parents[v]
        child, = induced.pop(v)
        induced[parent].remove(v)
        induced[parent].add(child)
    assert {v for v in induced if not induced[v]} == set(selected)
    assert set(selected) <= set(labels)
    return induced


def interpretations(graph, kind, sinks, orientation_leaf=None):
    """Read the side words of a small induced DAG under all generator matches."""
    arcs, terminal = GENERATORS[kind]
    names = sorted({v for edge in arcs for v in edge})
    parents = incoming(graph)
    leaves = {v for v in graph if not graph[v]}
    internal = set(graph) - leaves
    core = {v for v in internal if len(parents[v]) != 1 or len(graph[v] & internal) != 1}
    if len(core) != len(names) or not set(sinks) <= leaves:
        raise IncompleteMarker("projected graph does not preserve the full generator")
    structural_edges = []
    for v in core:
        for u in graph[v] & internal:
            word = []
            while u not in core:
                leaf, = graph[u] & leaves
                word.append(leaf)
                u, = graph[u] & internal
            structural_edges.append((v, u, tuple(word)))
    options = []
    for named in permutations(names):
        f = dict(zip(core, named))
        if Counter((f[u], f[v]) for u, v, _ in structural_edges) != Counter(arcs):
            continue
        if any(f.get(next(iter(parents[leaf]))) != side for leaf, side in zip(sinks, terminal)):
            continue
        by_pair = defaultdict(list)
        for u, v, word in structural_edges:
            by_pair[f[u], f[v]].append(word)
        endpoints = list(dict.fromkeys(arcs))
        for choices in product(*(permutations(by_pair[e]) for e in endpoints)):
            assignment = dict(zip(endpoints, map(iter, choices)))
            words = tuple(next(assignment[e]) for e in arcs)
            if orientation_leaf is not None:
                needle = next((k for k, word in enumerate(words) if orientation_leaf in word), None)
                if needle is None:
                    continue
                a, b = arcs[needle]
                if kind == "2c" and "p" not in (a, b):
                    continue
                if kind == "2d" and needle != 2:
                    continue
            options.append(words)
    if not options:
        raise IncompleteMarker("no anchored interpretation of this restriction")
    return options


def unique(values):
    values = set(values)
    if len(values) != 1:
        raise IncompleteMarker("marker does not supply a unique local decision")
    return next(iter(values))


def location(words, x):
    return next(i for i, word in enumerate(words) if x in word)


def assemble(labels, kind, sinks, orientation_leaf, oracle):
    """Read sides and sort their leaves using marker restrictions on demand."""
    arcs, _ = GENERATORS[kind]
    cache = {}

    def ask(selected):
        key = frozenset(selected)
        if key not in cache:
            cache[key] = oracle(key)
        if cache[key] is None:
            raise IncompleteMarker(f"unavailable marker {sorted(key)}")
        return cache[key]

    side = [[] for _ in arcs]
    for x in labels:
        if x in sinks:
            continue
        chosen = {*sinks, x}
        if orientation_leaf is not None:
            chosen.add(orientation_leaf)
        words = interpretations(ask(chosen), kind, sinks, orientation_leaf)
        side[unique(location(w, x) for w in words)].append(x)

    def compare(x, y):
        selected = {*sinks, x, y}
        orientation = orientation_leaf if kind == "2d" else None
        if orientation is not None:
            selected.add(orientation)
        words = interpretations(ask(selected), kind, sinks, orientation)
        result = []
        for w in words:
            arm = w[location(w, x)]
            if y not in arm:
                raise IncompleteMarker("the marker contradicts the side assignment")
            result.append(-1 if arm.index(x) < arm.index(y) else 1)
        return unique(result)

    return tuple(tuple(sorted(leaves, key=cmp_to_key(compare))) for leaves in side), len(cache)


def partial_order(labels, relations):
    """One topological ordering and whether it is unique."""
    successor = {v: set() for v in labels}
    parents = {v: 0 for v in labels}
    for a, b in set(relations):
        successor[a].add(b)
        parents[b] += 1
    ready = [v for v in labels if not parents[v]]
    order = []
    one = True
    while ready:
        one = one and len(ready) == 1
        v = ready.pop()
        order.append(v)
        for u in successor[v]:
            parents[u] -= 1
            if not parents[u]:
                ready.append(u)
    if len(order) != len(labels):
        raise ValueError("cyclic precedence evidence")
    return tuple(order), one


def marker_signature(graph, labels):
    """Canonical adjacency of a bounded-size rooted labeled marker."""
    leaves = sorted(labels)
    labels_at = {v: i for i, v in enumerate(leaves)}
    parent = incoming(graph)
    by_degree = defaultdict(list)
    for v in set(graph) - set(leaves):
        attached = tuple(sorted(labels_at[u] for u in graph[v] if u in labels_at))
        by_degree[len(parent[v]), len(graph[v]), attached].append(v)
    slots = [by_degree[key] for key in sorted(by_degree)]
    signatures = []
    for choices in product(*(permutations(slot) for slot in slots)):
        order = leaves + [v for group in choices for v in group]
        index = {v: i for i, v in enumerate(order)}
        signatures.append(tuple(tuple(sorted(index[u] for u in graph[v])) for v in order))
    return min(signatures)


def voted_oracle(observations):
    """Take a strict topology majority among the nonmissing marker observations."""

    def request(selected):
        counts = Counter()
        witnesses = {}
        observed = 0
        for graph in observations(selected):
            if graph is None:
                continue
            observed += 1
            if len(graph) > 13 or {v for v, children in graph.items() if not children} != selected:
                continue
            try:
                signature = marker_signature(graph, selected)
            except (ValueError, KeyError, StopIteration):
                continue
            counts[signature] += 1
            witnesses[signature] = graph
        if not counts:
            return None
        best, count = counts.most_common(1)[0]
        return witnesses[best] if 2 * count > observed else None

    return request


def discover_seed(labels, oracle):
    """Find a generator-preserving trinet by fixing one reference label."""
    labels = tuple(labels)
    if len(labels) < 3:
        raise ValueError("three taxa are needed for seed discovery")
    reference, *other = labels
    calls = 0
    for b, c in combinations(other, 2):
        marker = oracle(frozenset((reference, b, c)))
        calls += 1
        if marker is None:
            continue
        chosen = (reference, b, c)
        for kind, (_, terminal) in GENERATORS.items():
            for sinks in permutations(chosen, len(terminal)):
                orientation_candidates = (None,)
                if kind in ("2c", "2d"):
                    orientation_candidates = tuple(x for x in chosen if x not in sinks)
                for extra in orientation_candidates:
                    try:
                        interpretations(marker, kind, sinks, extra)
                    except (ValueError, KeyError, StopIteration):
                        continue
                    return kind, sinks, extra, calls
    raise IncompleteMarker("no generator-preserving trinet found")
