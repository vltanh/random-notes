"""Pairwise reductions and exact binary signed cut optimization for PPS."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product


@dataclass
class Parts:
    graph: object
    children: list
    base: tuple
    base_edges: tuple
    reticulations: tuple


def decompose(graph):
    children = [[] for _ in graph.labels]
    parents = [[] for _ in graph.labels]
    for u, v in graph.edges:
        children[u].append(v)
        parents[v].append(u)
    reticulations = [v for v, incoming in enumerate(parents) if len(incoming) == 2]
    base = {graph.root}
    pending = [graph.root]
    while pending:
        v = pending.pop()
        for child in children[v]:
            if len(parents[child]) == 1:
                pending.append(child)
                base.add(child)
    if any(any(u not in base for u in parents[h]) for h in reticulations):
        raise ValueError("the pairwise reduction requires reticulation depth at most one")
    base_edges = tuple((u, v) for u, v in graph.edges if u in base and v in base)
    return Parts(graph, children, tuple(sorted(base)), base_edges,
                 tuple((h, *parents[h]) for h in reticulations))


def pair_tables(parts, alphabet):
    """Return the exact Hamming continuation cost at each hybrid for every parent pair."""
    from functools import cache

    alphabet = tuple(sorted(set(alphabet)))
    if not alphabet or any(label is not None and label not in alphabet
                           for label in parts.graph.labels):
        raise ValueError("the alphabet must include every observed state")
    sets = tuple(frozenset(a) for size in (1, 2) for a in combinations(alphabet, size))

    @cache
    def future(v, present):
        label = parts.graph.labels[v]
        if label is not None:
            return 0 if present == {label} else float("inf")
        return sum(min(len(following - present) + future(child, following)
                       for following in sets if len(following) <= len(present))
                   for child in parts.children[v])

    return {h: {(a, b): min(len(present - {a, b}) + future(h, present)
                            for present in sets)
                for a, b in product(alphabet, repeat=2)}
            for h, _, _ in parts.reticulations}


@dataclass
class Energy:
    """Integral energy equal to twice the PPS objective."""
    unary: dict
    edge: dict
    constant: int = 0

    def value(self, assignment):
        return (self.constant + sum(cost[assignment[v]] for v, cost in self.unary.items())
                + sum(cost for (u, v), cost in self.edge.items()
                      if assignment[u] != assignment[v]))


def descendants(parts, root):
    pending = [root]
    while pending:
        v = pending.pop()
        yield v
        pending.extend(parts.children[v])


def binary_energy(parts):
    """Build the residual signed graph after fixing the backbone leaves."""
    if any(label is not None and label not in (0, 1) for label in parts.graph.labels):
        raise ValueError("the cut reduction requires a binary character")
    unary = {v: [0, 0] for v in parts.base if parts.graph.labels[v] is None}
    edge = defaultdict(int)
    constant = 0
    for u, v in parts.base_edges:
        if v in unary:
            edge[tuple(sorted((u, v)))] += 2
        else:
            unary[u][1-parts.graph.labels[v]] += 2
    for h, u, v in parts.reticulations:
        observed = {parts.graph.labels[z] for z in descendants(parts, h)}
        a, b = int(1 in observed), int(0 in observed)
        constant += 2*a
        for parent in (u, v):
            unary[parent][1] += b-a
        edge[tuple(sorted((u, v)))] -= a+b
    return Energy(unary, {pair: w for pair, w in edge.items() if w}, constant)


def switching(energy, ignored=()):
    """Return vertex flips making every retained interaction positive, or None."""
    ignored = set(ignored)
    neighbors = {v: [] for v in energy.unary}
    for (u, v), weight in energy.edge.items():
        if (u, v) not in ignored:
            neighbors[u].append((v, weight < 0))
            neighbors[v].append((u, weight < 0))
    flip = {}
    for root in neighbors:
        if root in flip:
            continue
        flip[root] = 0
        pending = [root]
        while pending:
            v = pending.pop()
            for u, negative in neighbors[v]:
                required = flip[v] ^ negative
                if u in flip:
                    if flip[u] != required:
                        return None
                else:
                    flip[u] = required
                    pending.append(u)
    return flip


def fix(energy, assignment):
    unary = {v: list(cost) for v, cost in energy.unary.items() if v not in assignment}
    constant = energy.constant + sum(energy.unary[v][bit] for v, bit in assignment.items())
    edge = {}
    for (u, v), w in energy.edge.items():
        if u in assignment and v in assignment:
            constant += w * (assignment[u] != assignment[v])
        elif u in assignment:
            unary[v][1-assignment[u]] += w
        elif v in assignment:
            unary[u][1-assignment[v]] += w
        else:
            edge[(u, v)] = w
    return Energy(unary, edge, constant)


def cut(energy, flip):
    """Recover the minimum cut for a balanced energy using integer capacities."""
    import numpy as np
    from scipy.sparse import coo_array
    from scipy.sparse.csgraph import maximum_flow

    if not energy.unary:
        return energy.constant, {}
    index = {v: i+2 for i, v in enumerate(energy.unary)}
    entries = defaultdict(int)
    constant = energy.constant
    for v, cost in energy.unary.items():
        zero, one = cost[flip[v]], cost[1-flip[v]]
        shift = min(zero, one)
        constant += shift
        entries[(0, index[v])] += one-shift
        entries[(index[v], 1)] += zero-shift
    for (u, v), w in energy.edge.items():
        if w < 0:
            constant += w
        entries[(index[u], index[v])] += abs(w)
        entries[(index[v], index[u])] += abs(w)
    rows, cols, capacity = zip(*((u, v, c) for (u, v), c in entries.items()))
    size = len(index)+2
    network = coo_array((np.array(capacity, dtype=np.int64), (rows, cols)),
                        shape=(size, size)).tocsr()
    result = maximum_flow(network, 0, 1)
    residual = (network-result.flow).tocsr()
    reached, pending = {0}, [0]
    while pending:
        v = pending.pop()
        for i in range(residual.indptr[v], residual.indptr[v+1]):
            u = residual.indices[i]
            if residual.data[i] > 0 and u not in reached:
                reached.add(u)
                pending.append(u)
    assigned = {v: int(i not in reached) ^ flip[v] for v, i in index.items()}
    optimum = constant + int(result.flow_value)
    assert optimum == energy.value(assigned)
    return optimum, assigned


def solve_binary(energy, deleted=None):
    """Optimize by cuts. A supplied edge deletion set must leave a balanced graph."""
    flip = switching(energy)
    if flip is not None:
        return cut(energy, flip)
    if deleted is None:
        deleted = [pair for pair, weight in energy.edge.items() if weight < 0]
    else:
        deleted = list(deleted)
    if any(pair not in energy.edge for pair in deleted) or switching(energy, deleted) is None:
        raise ValueError("deleted interactions must leave a balanced graph")
    cover = sorted({u for u, _ in deleted})
    best = None
    for values in product((0, 1), repeat=len(cover)):
        pinned = dict(zip(cover, values, strict=True))
        reduced = fix(energy, pinned)
        pattern = switching(reduced)
        assert pattern is not None
        candidate, remaining = cut(reduced, pattern)
        if best is None or candidate < best[0]:
            best = candidate, pinned | remaining
    return best


def binary_lineages(parts, root_states):
    """Reconstruct minimizing PPS state sets for a fixed root-component labeling."""
    labels = parts.graph.labels
    answer = {v: {labels[v] if labels[v] is not None else root_states[v]} for v in parts.base}
    for h, u, v in parts.reticulations:
        observed = {labels[z] for z in descendants(parts, h)} - {None}
        incoming = answer[u] | answer[v]
        present = incoming if observed <= incoming else {0, 1}
        for z in descendants(parts, h):
            answer[z] = {labels[z]} if labels[z] is not None else set(present)
    return answer
