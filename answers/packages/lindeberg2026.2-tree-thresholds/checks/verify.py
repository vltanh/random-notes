"""Exhaustive tree and ranked-ultrametric checks independent of saturation."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from thresholds import cluster_tree, minimum_height_distances, saturated_distances


def labels(n):
    return tuple(combinations(range(n), 2)) + tuple((i, i) for i in range(n))


def relation_returns(relation, label_set):
    edges = set(relation)
    for p in label_set:
        edges |= {(a, b) for a, q in edges for r, b in edges if q == p == r}
    return edges


def predicates(order, raw, r, s, c):
    return (all((p, q) in order and (((q, p) in order) == ((q, p) in raw)) for p, q in r)
            and all((p, q) not in order and (q, p) not in order for p, q in s)
            and all((p, q) in order or (q, p) in order for p, q in c))


def partitions(remaining):
    if not remaining:
        yield ()
        return
    for k in range(len(remaining)):
        for more in combinations(remaining[1:], k):
            first = (remaining[0], *more)
            for tail in partitions(tuple(x for x in remaining if x not in first)):
                yield (first, *tail)


@lru_cache(maxsize=None)
def trees(remaining):
    if len(remaining) == 1:
        return remaining
    result = []
    for blocks in partitions(remaining):
        if len(blocks) > 1:
            result.extend(product(*(trees(block) for block in blocks)))
    return tuple(result)


def tree_order(tree, n):
    paths = {}

    def traverse(node, path):
        if isinstance(node, int):
            paths[node] = path
        else:
            for i, child in enumerate(node):
                traverse(child, (*path, i))

    traverse(tree, ())
    loc = {}
    for p in labels(n):
        left, right = (paths[x] for x in p)
        size = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b),
                    min(len(left), len(right)))
        loc[p] = left[:size]
    return frozenset((p, q) for p, q in product(loc, repeat=2)
                     if loc[p][:len(loc[q])] == loc[q]), max(map(len, paths.values()))


def implied_order(nodes, n):
    clusters = [frozenset(node["leaves"]) for node in nodes]
    location = {p: min((c for c in clusters if set(p) <= c), key=len) for p in labels(n)}
    return {(p, q) for p, q in product(location, repeat=2) if location[p] <= location[q]}


def check_instances():
    counts = Counter()
    rng = random.Random(260202)
    for n in range(1, 6):
        pair_labels = labels(n)
        full_orders = {tree_order(tree, n) for tree in trees(tuple(range(n)))}
        all_arcs = list(product(pair_labels, repeat=2))
        for i in range(120):
            if i % 3 == 0:
                order, _ = rng.choice(sorted(full_orders, key=lambda t: (t[1], sorted(t[0]))))
                candidate = list(order)
                r = set(rng.sample(candidate, rng.randint(0, min(6, len(candidate)))))
                r |= {(q, p) for p, q in r if (q, p) in order}
                incomparable = [a for a in all_arcs if a not in order and a[::-1] not in order]
                s = rng.sample(incomparable, rng.randint(0, min(2, len(incomparable))))
                c = rng.sample(candidate, rng.randint(0, min(2, len(candidate))))
            else:
                r = rng.sample(all_arcs, rng.randint(0, min(7, len(all_arcs))))
                s = rng.sample(all_arcs, rng.randint(0, min(2, len(all_arcs))))
                c = rng.sample(all_arcs, rng.randint(0, min(2, len(all_arcs))))
            raw = relation_returns(r, pair_labels)
            possible = [h for order, h in full_orders if predicates(order, raw, r, s, c)]
            best = min(possible, default=None)
            d = minimum_height_distances(n, r, s, c)
            assert (None if d is None else max(d.values())) == best
            counts["tuple_optima_checked"] += 1
            if d is not None:
                nodes = cluster_tree(tuple(range(n)), d)
                assert predicates(implied_order(nodes, n), raw, r, s, c)
                counts["constructive_tree_checks"] += 1
            for h in range(n):
                bounded = saturated_distances(n, h, r, s, c)
                assert (bounded is not None) == (best is not None and best <= h)
                counts["height_feasibility_checks"] += 1
        counts["labeled_tree_topologies"] += len(full_orders)
    return counts


def check_greatest(counts):
    rng = random.Random(22602)
    for n in range(2, 5):
        proper = list(combinations(range(n), 2))
        symbols = labels(n)
        valid_h = {}
        for h in range(1, 4):
            valid_h[h] = []
            for times in product(range(1, h + 1), repeat=len(proper)):
                d = {**dict(zip(proper, times)), **{(i, i): 0 for i in range(n)}}
                if any(sorted([d[i, j], d[i, k], d[j, k]])[-1] !=
                       sorted([d[i, j], d[i, k], d[j, k]])[-2]
                       for i, j, k in combinations(range(n), 3)):
                    continue
                order = {(p, q) for p, q in product(symbols, repeat=2)
                         if all(d[tuple(sorted((a, b)))] <= d[q] for a, b in product(p, q))
                         and d[p] <= d[q]}
                valid_h[h].append((d, order))
                counts["bounded_ultrametrics_enumerated"] += 1
        all_arcs = list(product(symbols, repeat=2))
        for h, ds in valid_h.items():
            for _ in range(50):
                _, order = rng.choice(ds)
                r = set(rng.sample(sorted(order), rng.randint(0, min(5, len(order)))))
                r |= {(q, p) for p, q in r if (q, p) in order}
                c = rng.sample(all_arcs, rng.randint(0, 2))
                s = rng.sample(all_arcs, rng.randint(0, 2))
                raw = relation_returns(r, symbols)
                feasible = [d for d, candidate in ds if predicates(candidate, raw, r, s, c)]
                got = saturated_distances(n, h, r, s, c)
                expected = {p: max(d[p] for d in feasible) for p in symbols} if feasible else None
                assert got == expected
                counts["greatest_bounded_ultrametrics_checked"] += 1


if __name__ == "__main__":
    counts = check_instances()
    check_greatest(counts)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
