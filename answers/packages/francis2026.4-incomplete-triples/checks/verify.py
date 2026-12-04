#!/usr/bin/env python3
"""Compare exact reconstruction against independent small-network switchings."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import random
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from incomplete_triples import ambiguity, complete, embedding, graph_parents, shortcuts


def signature(graph, n):
    parents = graph_parents(graph)
    fixed = {v: ps[0] for v, ps in enumerate(parents) if len(ps) == 1}
    retics = [v for v, ps in enumerate(parents) if len(ps) == 2]
    rows = set()
    for choices in product(*(parents[v] for v in retics)):
        p = fixed | dict(zip(retics, choices))
        paths = []
        for leaf in range(len(graph) - n, len(graph)):
            path = [leaf]
            while path[-1] != 0:
                path.append(p[path[-1]])
            paths.append(tuple(reversed(path)))
        for a, b, c in combinations(range(n), 3):
            pairings = [(a, b, c), (a, c, b), (b, c, a)]
            distance = []
            for x, y, z in pairings:
                shared = 0
                for v, w in zip(paths[x], paths[y]):
                    if v != w:
                        break
                    shared += 1
                distance.append((shared, (x, y, z)))
            rows.add(max(distance)[1])
    return frozenset(rows)


def valid_strict(graph, n):
    parents = graph_parents(graph)
    retics = {v for v, ps in enumerate(parents) if len(ps) == 2}
    if any(u >= v for u, children in enumerate(graph) for v in children):
        return False
    if (len(parents[0]), len(graph[0])) != (0, 2):
        return False
    for v in range(1, len(graph)):
        degrees = (len(parents[v]), len(graph[v]))
        if v >= len(graph) - n:
            if degrees != (1, 0):
                return False
        elif degrees not in ((1, 2), (2, 1)):
            return False
    if any(children and set(children) <= retics for children in graph):
        return False
    if any(shortcuts(graph)):
        return False
    parents_of_retics = {v for v, children in enumerate(graph) if retics.intersection(children)}
    return all(u not in retics | parents_of_retics
               for u, children in enumerate(graph) if parents_of_retics.intersection(children))


def reindex(graph, n):
    remaining = set(graph) - set(range(n))
    index = {}
    while remaining:
        target = min(v for v in remaining if not any(v in graph[u] for u in remaining))
        index[target] = len(index)
        remaining.remove(target)
    index.update({x: len(graph) - n + x for x in range(n)})
    return tuple(tuple(sorted(index[v] for v in graph[u]))
                 for u in sorted(graph, key=index.get))


@lru_cache(None)
def normal_lifts(n):
    if n == 2:
        return ({-1: {0, 1}, 0: set(), 1: set()},)
    result = []
    for b in range(n):
        def new_label(x):
            return x + 1 if x >= b else x
        for old in normal_lifts(n - 1):
            lower = {new_label(u): {new_label(v) for v in children}
                     for u, children in old.items()}
            internal = min(lower) - 1
            lower_r = (len(lower) - 2 * (n - 1) + 1) // 2
            donors = [None]
            if lower_r < (n - 1) // 2:
                donors += [(u, v) for u, children in lower.items() for v in children]
            for a in set(range(n)) - {b}:
                p, = (u for u, children in lower.items() if a in children)
                for donor in donors:
                    if donor == (p, a):
                        continue
                    new = {v: children.copy() for v, children in lower.items()}
                    new[b] = set()
                    new[p] = (new[p] - {a}) | {internal}
                    if donor is None:
                        new[internal] = {a, b}
                    else:
                        u, v = donor
                        new[u] = (new[u] - {v}) | {internal - 1}
                        new[internal] = {a, internal - 2}
                        new[internal - 1] = {v, internal - 2}
                        new[internal - 2] = {b}
                    if valid_strict(reindex(new, n), n):
                        result.append(new)
    return tuple(result)


def all_rows(n):
    return tuple(row for a, b, c in combinations(range(n), 3)
                 for row in [(a, b, c), (a, c, b), (b, c, a)])


def compare_small():
    rng = random.Random(20261204)
    lengths = []
    for n, expected in [(3, 6), (4, 69)]:
        universe = all_rows(n)
        realizable = {}
        for lower in normal_lifts(n):
            graph = reindex(lower, n)
            rows = signature(graph, n)
            offset = len(graph) - n
            assert rows == frozenset(row for row in universe
                                    if embedding(graph, tuple(offset + x for x in row)))
            r = (len(graph) - 2 * n + 1) // 2
            realizable[rows] = min(realizable.get(rows, r), r)
        assert len(realizable) == expected
        annotations = list(product((-1, 0, 1), repeat=len(universe))) if n == 3 else [
            tuple(rng.choices((-1, 0, 1), weights=(2, 4, 3), k=len(universe)))
            for _ in range(72)
        ]
        lengths.append(len(annotations))
        for signs in annotations:
            present = {row for row, s in zip(universe, signs) if s == 1}
            absent = {row for row, s in zip(universe, signs) if s == -1}
            feasible = [(rows, r) for rows, r in realizable.items()
                        if present <= rows and not (absent & rows)]
            ans = complete(n, present, absent)
            if feasible:
                assert ans.status == 'feasible'
                assert ans.reticulations == min(r for _, r in feasible)
                assert valid_strict(ans.graph, n)
                assert (signature(ans.graph, n), ans.reticulations) in feasible
            else:
                assert ans.status == 'infeasible'
            if n == 3:
                label, _, _ = ambiguity(n, present, absent)
                assert label == ['infeasible', 'unique', 'ambiguous'][min(2, len(feasible))]
    print(f'PASS: {sum(lengths)} signed masks against all 6 three-label and 69 four-label images', flush=True)


def ladder(r):
    """Stack-size bound witness. Each next cycle replaces the hybrid-side leaf."""
    graph = {}
    for i in range(r):
        root, left, right, hybrid = (-j - 1 for j in range(4 * i, 4 * (i + 1)))
        graph[root] = {left, right}
        graph[left] = {hybrid, 2 * i}
        graph[right] = {hybrid, 2 * i + 1}
        graph[hybrid] = {-4 * (i + 1) - 1 if i + 1 < r else 2 * r}
    graph.update({v: set() for v in range(2 * r + 1)})
    return reindex(graph, 2 * r + 1)


def check_ladders():
    for r in range(1, 9):
        graph = ladder(r)
        n = 2 * r + 1
        assert valid_strict(graph, n)
        assert sum(len(p) == 2 for p in graph_parents(graph)) == r
    print('PASS: sharp reticulation bound ladder witnesses for r=1,...,8', flush=True)


def example(n, support, negatives, expected=None):
    started = monotonic()
    result = complete(n, support, negatives, timeout_ms=15000)
    assert result.status == 'feasible', result
    if expected is not None:
        assert result.reticulations == expected
    rows = signature(result.graph, n)
    assert support <= rows and not (negatives & rows)
    assert valid_strict(result.graph, n)
    print(f'PASS: n={n}, {len(support)} positive and {len(negatives)} negative rows, '
          f'{result.reticulations} minimum reticulations, {result.cuts} cuts, {monotonic()-started:.3f}s',
          flush=True)


def run_examples():
    # Both sides of one horn conflict in the first example. The next two
    # examples give more positive and negative constraints on ladder graphs.
    example(4, {(0, 1, 2), (0, 2, 1)}, {(0, 1, 3), (0, 2, 3)})
    rows = signature(ladder(2), 5)
    example(5, rows - {(2, 3, 0)}, set(), expected=2)
    rng = random.Random(2026)
    for r in (2, 3):
        graph = ladder(r)
        n = 2 * r + 1
        rows = signature(graph, n)
        example(n, set(rng.sample(sorted(rows), 2 * r + 3)),
                set(rng.sample(sorted(set(all_rows(n)) - rows), r)))


if __name__ == '__main__':
    compare_small()
    check_ladders()
    run_examples()
