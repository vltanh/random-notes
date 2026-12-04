"""Exact enumeration of closure, realizability and basis exchange."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from matroid import blocked_pair, dag_order, obstruction, partition


def subsets(items):
    values = sorted(items)
    for size in range(len(values) + 1):
        yield from map(frozenset, combinations(values, size))


def transitive(relation):
    result = set(relation)
    support = {p for edge in relation for p in edge}
    for mid in support:
        left = {p for p, q in result if q == mid}
        right = {q for p, q in result if p == mid}
        result.update(product(left, right))
    return result


def literal_plus(ground, leaves):
    labels = {p for edge in ground for p in edge} | {(x,) for x in leaves}
    relation = ground | {(p, p) for p in labels}
    while True:
        old_size = len(relation)
        relation = transitive(relation)
        for q in labels:
            mask = {x for p, t in relation if q == t for x in p}
            relation.update((p, q) for p in labels if set(p) <= mask)
        if old_size == len(relation):
            return relation


def independent_lca_order(vertices, arcs):
    leaves = sorted(set(vertices) - {v for v, _ in arcs})
    above = transitive(set(arcs) | {(v, v) for v in vertices})
    labels = [(x,) for x in leaves] + list(combinations(leaves, 2))
    loc = {}
    for p in labels:
        ancestors = {v for v in vertices if all((v, x) in above for x in p)}
        lowest = {v for v in ancestors
                  if not any(v != w and (v, w) in above for w in ancestors)}
        if len(lowest) == 1:
            loc[p] = next(iter(lowest))
    return leaves, {(p, q) for p, q in product(loc, repeat=2) if (loc[q], loc[p]) in above}


def realizes(ground, order):
    paths = transitive(ground)
    return all((p, q) in order and (((q, p) in paths) == ((q, p) in order))
               for p, q in ground)


def minimal_generators(ground, order, leaves):
    assert realizes(ground, order)
    closure = literal_plus(ground, leaves)
    minimal = set()
    for candidate in subsets(ground):
        if not any(base <= candidate for base in minimal):
            if realizes(candidate, order) and literal_plus(candidate, leaves) == closure:
                minimal.add(candidate)
    return minimal


def bases_exchange(bases):
    return all(any((a - {edge}) | {replacement} in bases for replacement in b - a)
               for a, b in product(bases, repeat=2) for edge in a - b)


def check_graph(vertices, arcs, counts, rng, whole_positive=False):
    leaves, order = dag_order(vertices, arcs)
    assert (leaves, order) == independent_lca_order(vertices, arcs)
    counts["dag_orders_checked"] += 1
    comparable = {(p, q) for p, q in order if len(p) == len(q) == 2 and p != q}
    assert (blocked_pair(order) is None) == (not comparable)
    if not comparable:
        if whole_positive:
            grounds = subsets(order)
        else:
            candidates = sorted(order)
            grounds = [frozenset(rng.sample(candidates, rng.randint(0, min(8, len(candidates)))))]
        for ground in grounds:
            forced, parallel, _ = partition(ground)
            predicted = {frozenset(forced | set(selection)) for selection in product(*parallel)}
            exhaustive = minimal_generators(ground, order, leaves)
            assert predicted == exhaustive
            assert bases_exchange(exhaustive)
            counts["positive_ground_relations_checked"] += 1
        return

    for p, q in comparable:
        equal = (q, p) in order
        a, b = map(frozenset, obstruction(p, q, equal))
        assert literal_plus(a, leaves) == literal_plus(b, leaves)
        ground = a | b
        bases = minimal_generators(ground, order, leaves)
        assert a in bases and b in bases
        assert not bases_exchange(bases)
        fixture = ("equal_disjoint" if not set(p).intersection(q) else "equal_overlap") if equal else "strict"
        counts[fixture + "_obstructions_checked"] += 1


if __name__ == "__main__":
    counts = Counter()
    rng = random.Random(262109)
    small = tuple("abcde")
    for arcs in subsets(combinations(small, 2)):
        check_graph(small, arcs, counts, rng)
    for _ in range(80):
        vertices = tuple("abcdefg")
        arcs = [edge for edge in combinations(vertices, 2) if rng.random() < 0.3]
        check_graph(vertices, arcs, counts, rng)
    check_graph(tuple("rabcd"), [("r", leaf) for leaf in "abcd"], counts, rng)
    check_graph(tuple("rstuab"), [("r", "s"), ("r", "a"), ("s", "a"), ("s", "b")],
                counts, rng)
    check_graph(tuple("ruvwabc"), [("r", p) for p in "uvw"] +
                [("u", x) for x in "abc"] + [("v", x) for x in "ac"] +
                [("w", x) for x in "bc"], counts, rng, whole_positive=True)
    nodes = ["ab", "ac", "bc"]
    check_graph(["r", "a", "b", "c", *nodes], [("r", p) for p in nodes] +
                [(p, leaf) for p in nodes for leaf in p], counts, rng, whole_positive=True)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
