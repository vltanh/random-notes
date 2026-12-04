"""Minimum generators for the common-anchor subclass of LCA constraints."""
from itertools import combinations


def adjacency_list(vertices, arcs):
    adjacency = {vertex: [] for vertex in vertices}
    for source, target in arcs:
        adjacency[source].append(target)
    return adjacency


def reached_from(adjacency, start):
    seen = {start}
    pending = [start]
    for vertex in pending:
        for target in adjacency[vertex]:
            if target not in seen:
                seen.add(target)
                pending.append(target)
    return seen


def reachability(vertices, arcs):
    adjacency = adjacency_list(vertices, arcs)
    return {vertex: reached_from(adjacency, vertex) for vertex in adjacency}


def common_anchor_relation(anchor, leaves, arcs):
    """Translate a labeled directed graph to relations between anchor pairs."""
    if anchor in leaves:
        raise ValueError("the anchor must not be a non-anchor leaf")
    symbols = {x: frozenset([anchor, x]) for x in leaves}
    return {(symbols[a], symbols[b]) for a, b in arcs}


def common_anchor_closure(anchor, leaves, arcs):
    """Compute the full + closure, including diagonal-to-pair comparisons."""
    arcs = tuple(arcs)
    relation = common_anchor_relation(anchor, leaves, arcs)
    # Recover supported vertex labels from relation endpoints.
    active = {x for a, b in arcs for x in (a, b)}
    reach = reachability(active, arcs)
    symbols = {x: frozenset([anchor, x]) for x in active}
    diagonals = {x: frozenset([x]) for x in [anchor, *leaves]}
    closed = set(relation) | {(d, d) for d in diagonals.values()}
    for a in active:
        for b in reach[a]:
            closed.add((symbols[a], symbols[b]))
            closed.add((diagonals[a], symbols[b]))
            closed.add((diagonals[anchor], symbols[b]))
    return closed


def smallest_strong_subgraph(vertices, arcs):
    """Exact subset search local to a nontrivial strongly connected component."""
    root = next(iter(vertices))
    for size in range(len(vertices), len(arcs) + 1):
        for candidate in combinations(arcs, size):
            forward = adjacency_list(vertices, candidate)
            if len(reached_from(forward, root)) == len(vertices):
                backward = adjacency_list(vertices, ((b, a) for a, b in candidate))
                if len(reached_from(backward, root)) == len(vertices):
                    return set(candidate)
    raise ValueError("the supplied component is not strongly connected")


def minimum_common_anchor_arcs(vertices, arcs, maximum_scc=None):
    """Use the exact condensation decomposition of minimum equivalent digraph."""
    vertices = tuple(vertices)
    if len(vertices) != len(set(vertices)):
        raise ValueError("duplicate vertex labels")
    edges = set(tuple(edge) for edge in arcs)
    if any(a == b or a not in vertices or b not in vertices for a, b in edges):
        raise ValueError("expected loop-free arcs on the supplied vertices")
    reach = reachability(vertices, edges)
    remaining = set(vertices)
    groups = []
    group_id = {}
    for v in vertices:
        if v not in remaining:
            continue
        group = {w for w in reach[v] if v in reach[w]}
        ident = len(groups)
        groups.append(group)
        remaining -= group
        group_id.update((w, ident) for w in group)

    if maximum_scc is not None and any(len(group) > maximum_scc for group in groups):
        raise ValueError("component exceeds the requested exact-search size cap")

    inner = [[] for _ in groups]
    connecting = {}
    for a, b in sorted(edges):
        left, right = group_id[a], group_id[b]
        if left == right:
            inner[left].append((a, b))
        else:
            connecting.setdefault((left, right), (a, b))

    result = set()
    for vertices_in_group, edges_in_group in zip(groups, inner, strict=True):
        if len(vertices_in_group) > 1:
            result.update(smallest_strong_subgraph(vertices_in_group, edges_in_group))

    component_reach = reachability(range(len(groups)), connecting)
    for (a, b), witness in connecting.items():
        if not any(b in component_reach[c] for c in component_reach[a] - {a, b}):
            result.add(witness)
    return result
