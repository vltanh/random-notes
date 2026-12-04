"""Canonical subset and proof-guided exact LCA relation repair."""
from functools import lru_cache


def invalid_leaf_edges(arcs):
    return {edge for edge in arcs if len(edge[1]) == 1 and edge[0] != edge[1]}


def raw_reach(arcs):
    adjacency = {p: set() for edge in arcs for p in edge}
    for p, q in arcs:
        adjacency[p].add(q)
    reached = {}
    for p in adjacency:
        queue, seen = [p], {p}
        for q in queue:
            for r in adjacency[q] - seen:
                queue.append(r)
                seen.add(r)
        reached[p] = seen
    return reached


def closure_proofs(leaves, arcs):
    """Compute plus closure and a finite input explanation per conclusion."""
    supplied = {(x,): frozenset() for x in leaves}
    proofs = {}
    for p, q in sorted(arcs):
        support = frozenset({(p, q)})
        supplied.setdefault(p, support)
        supplied.setdefault(q, support)
        proofs[p, q] = support
    for p, witness in supplied.items():
        proofs.setdefault((p, p), witness)

    labels = tuple(supplied)
    while True:
        before = len(proofs)
        columns = {q: set() for q in labels}
        rows = {p: set() for p in labels}
        for p, q in proofs:
            columns[q].add(p)
            rows[p].add(q)
        for mid in labels:
            for p in columns[mid]:
                for q in rows[mid]:
                    if (p, q) not in proofs:
                        proofs[p, q] = proofs[p, mid] | proofs[mid, q]
        for q in labels:
            by_leaf = {}
            for p in sorted(columns[q]):
                for leaf in p:
                    by_leaf.setdefault(leaf, proofs[p, q])
            for p in labels:
                if (p, q) not in proofs and all(x in by_leaf for x in p):
                    proofs[p, q] = supplied[p].union(*(by_leaf[x] for x in p))
        if len(proofs) == before:
            return proofs


def canonical_split(leaves, arcs):
    """Return the uniquely largest subset realized by the original scaffold."""
    arcs = frozenset(arcs)
    if invalid_leaf_edges(arcs):
        raise ValueError("the canonical DAG requires (X1)")
    raw = raw_reach(arcs)
    proof = closure_proofs(leaves, arcs)
    bad = frozenset((p, q) for p, q in arcs if (q, p) in proof and p not in raw[q])
    return arcs - bad, bad


def conflict_certificate(leaves, arcs):
    """Return one inclusion-minimal core for its distinguished bad arc."""
    forbidden = invalid_leaf_edges(arcs)
    if forbidden:
        bad = min(forbidden)
        return bad, frozenset({bad})
    raw = raw_reach(arcs)
    proof = closure_proofs(leaves, arcs)
    choices = [((p, q), proof[q, p] | {(p, q)}) for p, q in arcs
               if (q, p) in proof and p not in raw[q]]
    if not choices:
        return None
    bad, core = min(choices, key=lambda c: (len(c[1]), sorted(c[1]), c[0]))
    p, q = bad
    for arc in sorted(core - {bad}):
        candidate = core - {arc}
        if (q, p) in closure_proofs(leaves, candidate):
            core = candidate
    return bad, core


def conflict(leaves, arcs):
    """Return a core that every realizable subset of this residual must hit."""
    result = conflict_certificate(leaves, arcs)
    return None if result is None else result[1]


def minimum_deletions(leaves, arcs):
    """Find one exact repair by progressively bounding the number deleted."""
    arcs = frozenset(arcs)
    forbidden = invalid_leaf_edges(arcs)
    allowed = arcs - forbidden
    _, canonical_bad = canonical_split(leaves, allowed)

    @lru_cache(maxsize=None)
    def search(residual, budget):
        core = conflict(leaves, residual)
        if core is None:
            return residual
        if budget == 0:
            return None
        for edge in sorted(core):
            solution = search(residual - {edge}, budget - 1)
            if solution is not None:
                return solution
        return None

    for budget in range(len(canonical_bad) + 1):
        solution = search(allowed, budget)
        if solution is not None:
            return solution, arcs - solution
    raise AssertionError("the canonical repair bounds the exact search")
