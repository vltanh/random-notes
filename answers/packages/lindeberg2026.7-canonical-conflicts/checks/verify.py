"""Enumerate exact repairs and test closure certificates independently."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from repair import (canonical_split, closure_proofs, conflict_certificate,
                    invalid_leaf_edges, minimum_deletions)


def subsets(items):
    ordered = sorted(items)
    for size in range(len(ordered) + 1):
        yield from map(frozenset, combinations(ordered, size))


def tc(relation):
    result = set(relation)
    labels = {p for edge in relation for p in edge}
    for r in labels:
        pred = {p for p, q in result if q == r}
        succ = {q for p, q in result if p == r}
        result.update(product(pred, succ))
    return result


def literal_plus(leaves, arcs):
    labels = {(x,) for x in leaves} | {p for edge in arcs for p in edge}
    result = set(arcs) | {(p, p) for p in labels}
    while True:
        expanded = tc(result)
        for q in labels:
            mask = {x for p, t in result if t == q for x in p}
            expanded.update((p, q) for p in labels if set(p) <= mask)
        if expanded == result:
            return result
        result = expanded


def valid(leaves, arcs):
    if any(len(q) == 1 and p != q for p, q in arcs):
        return False
    closed = literal_plus(leaves, arcs)
    raw = tc(arcs)
    return all((q, p) in raw or (q, p) not in closed for p, q in arcs)


def realizes_in_order(arcs, order):
    raw = tc(arcs)
    return all((p, q) in order and (((q, p) in raw) == ((q, p) in order)) for p, q in arcs)


def canonical_order_from_quotient(leaves, arcs):
    """Construct the actual quotient and calculate the pair LCAs on it."""
    weak = literal_plus(leaves, arcs)
    labels = {p for p, _ in weak}
    classes = {p: frozenset(q for q in labels if (p, q) in weak and (q, p) in weak)
               for p in labels}
    vertices = set(classes.values())
    order = {(classes[p], classes[q]) for p, q in weak}
    lcas = {}
    for p in labels:
        options = {v for v in vertices if all((classes[(x,)], v) in order for x in p)}
        lowest = {v for v in options if not any(v != w and (w, v) in order for w in options)}
        assert lowest == {classes[p]}
        lcas[p] = next(iter(lowest))
    return {(p, q) for p, q in product(lcas, repeat=2) if (lcas[p], lcas[q]) in order}


def check_instance(leaves, arcs, counts):
    proofs = closure_proofs(leaves, arcs)
    assert set(proofs) == literal_plus(leaves, arcs)
    for edge, core in proofs.items():
        assert core <= arcs and edge in literal_plus(leaves, core)
        counts["positive_derivations_checked"] += 1
    certificate = conflict_certificate(leaves, arcs)
    assert (certificate is None) == valid(leaves, arcs)
    exact, deleted = minimum_deletions(leaves, arcs)
    allowed = arcs - invalid_leaf_edges(arcs)
    order = canonical_order_from_quotient(leaves, allowed)
    kept, bad = canonical_split(leaves, allowed)
    assert realizes_in_order(kept, order)
    assert bad == allowed - kept
    if allowed:
        assert kept
    best = 0
    for sub in subsets(arcs):
        if sub <= allowed and realizes_in_order(sub, order):
            assert sub <= kept
            counts["fixed_scaffold_subsets_checked"] += 1
        if valid(leaves, sub):
            best = max(best, len(sub))
            if certificate:
                _, core = certificate
                assert not core <= sub
        counts["subsets_checked"] += 1
    assert valid(leaves, exact) and len(exact) == best and set(exact) | set(deleted) == arcs
    if certificate:
        bad, core = certificate
        p, q = bad
        assert core <= arcs and bad in core
        assert not valid(leaves, core)
        if not invalid_leaf_edges(core):
            assert (q, p) in literal_plus(leaves, core) and (q, p) not in tc(arcs)
            for e in core - {bad}:
                assert (q, p) not in literal_plus(leaves, core - {e})
        counts["conflicts_checked"] += 1
    counts["optima_checked"] += 1


def chain(n):
    p = tuple(("a", f"b{i}") for i in range(n - 1))
    r, q = ("c", "z"), ("a", "c")
    path = (r, *p, q)
    return ("a", "c", "z", *(b for _, b in p)), frozenset(zip(path, path[1:]))


if __name__ == "__main__":
    counts = Counter()
    leaves = tuple("abcd")
    labels = [(x,) for x in leaves] + list(combinations(leaves, 2))
    choices = list(product(labels, repeat=2))
    allowed = [edge for edge in choices if edge[0] == edge[1] or len(edge[1]) == 2]
    rng = random.Random(202607)
    for i in range(180):
        ground = choices if i % 5 == 0 else allowed
        arcs = frozenset(rng.sample(ground, rng.randint(1, 8)))
        check_instance(leaves, arcs, counts)
    for n in range(2, 10):
        leaves, arcs = chain(n)
        kept, _ = canonical_split(leaves, arcs)
        solu, dead = minimum_deletions(leaves, arcs)
        assert len(arcs) == n and len(kept) == 1 and len(solu) == n - 1 and len(dead) == 1
        check_instance(leaves, arcs, counts)
        counts["sharp_family_instances"] += 1

    # A realizable relation may contain a nonrealizable subset.
    p, q = ("a", "b"), ("a", "c")
    arcs = frozenset({(p, q), (q, p), (("c",), p), (("b",), q)})
    assert valid("abc", arcs) and not valid("abc", arcs - {(q, p)})
    check_instance(tuple("abc"), arcs, counts)
    check_instance(tuple("abc"), arcs - {(q, p)}, counts)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
