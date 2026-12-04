#!/usr/bin/env python3
"""Exact synthetic switching checks and optional finite normal-network census."""
import argparse
from functools import lru_cache
from itertools import combinations, product
import random

A, B, C, D = range(4)
ROOT, P, Q, V, T, S, U = range(-1, -8, -1)
CORE = {
    ROOT: {P, Q}, P: {A, V}, Q: {V, T}, V: {S}, T: {D, U},
    S: {B, U}, U: {C}, A: set(), B: set(), C: set(), D: set(),
}
SIGMA = {A: D, B: C, C: B, D: A}
STEM = None
SLOTS = (STEM, (ROOT, P), (ROOT, Q), (P, A), (P, V), (Q, V),
         (Q, T), (V, S), (T, D), (T, U), (S, B), (S, U), (U, C))
MATCHES = {
    STEM: STEM, (ROOT, P): (ROOT, Q), (ROOT, Q): (ROOT, P),
    (P, A): (T, A), (T, D): (P, D), (S, B): (U, B), (U, C): (S, C),
}
EXPECTED = (
    ('111111', '111111'), ('332333', '554555'), ('554555', '332333'),
    ('222333', '554544'), ('662333', '554566'), ('554767', '762733'),
    ('554545', '322333'), ('466323', '546562'), ('554544', '222333'),
    ('554546', '622333'), ('466223', '546462'), ('466623', '546662'),
    ('546462', '466223'),
)


def relabel(graph, labels):
    return {labels.get(v, v): {labels.get(w, w) for w in children}
            for v, children in graph.items()}


MIRROR = relabel(CORE, SIGMA)


def mirrored_slot(slot):
    if slot is STEM:
        return STEM
    v, w = slot
    return v, SIGMA.get(w, w)


def extend(core, lists):
    graph = {v: children.copy() for v, children in core.items()}
    vertex = min(graph) - 1
    for slot, leaves in lists.items():
        if not leaves:
            continue
        if slot is STEM:
            below = ROOT
        else:
            above, below = slot
            graph[above].remove(below)
            graph[above].add(vertex)
        for i, leaf in enumerate(leaves):
            continuation = below if i == len(leaves) - 1 else vertex - 1
            graph[vertex] = {leaf, continuation}
            graph[leaf] = set()
            vertex -= 1
    return graph


def parents_of(graph):
    parents = {v: set() for v in graph}
    for v, children in graph.items():
        for w in children:
            parents[w].add(v)
    return parents


def triple(a, b, c):
    return min(a, b), max(a, b), c


def displayed_triples(graph):
    """Switch one incoming arc per reticulation, then use LCA depths."""
    parents = parents_of(graph)
    old_leaves = sorted(v for v, children in graph.items() if not children)
    root, = (v for v in graph if not parents[v])
    branch_vertices = [v for v in graph if len(parents[v]) == 2]
    unique_parents = {v: next(iter(ps)) for v, ps in parents.items() if len(ps) == 1}
    result = set()
    for choices in product(*(parents[v] for v in branch_vertices)):
        pre = unique_parents | dict(zip(branch_vertices, choices))
        paths = {}
        for leaf in old_leaves:
            v = leaf
            path = [v]
            while v != root:
                v = pre[v]
                path.append(v)
            paths[leaf] = tuple(reversed(path))
        depths = {}
        for a, b in combinations(old_leaves, 2):
            depth = 0
            for v, w in zip(paths[a], paths[b]):
                if v != w:
                    break
                depth += 1
            depths[a, b] = depth
        for a, b, c in combinations(old_leaves, 3):
            possibilities = ((depths[a, b], (a, b, c)),
                             (depths[a, c], (a, c, b)),
                             (depths[b, c], (b, c, a)))
            depth, row = max(possibilities)
            assert sum(d == depth for d, _ in possibilities) == 1
            result.add(row)
    return frozenset(result)


def single_mask(core, slot):
    e = 4
    rows = displayed_triples(extend(core, {slot: [e]}))
    return ''.join(str((triple(x, y, e) in rows)
                       + 2 * (triple(x, e, y) in rows)
                       + 4 * (triple(y, e, x) in rows))
                   for x, y in combinations(range(4), 2))


def check_extensions():
    assert displayed_triples(CORE) == displayed_triples(MIRROR)
    assert len(displayed_triples(CORE)) == 8
    assert canonical(CORE) != canonical(MIRROR)
    left = {slot: single_mask(CORE, slot) for slot in SLOTS}
    right = {mirrored_slot(slot): single_mask(MIRROR, mirrored_slot(slot))
             for slot in SLOTS}
    assert tuple((left[slot], right[mirrored_slot(slot)]) for slot in SLOTS) == EXPECTED
    assert {(i, j) for i, j in product(left, right) if left[i] == right[j]} == set(MATCHES.items())
    rng = random.Random(20261204)
    for _ in range(125):
        ext = {slot: [] for slot in MATCHES}
        for label in range(4, rng.randint(8, 17)):
            ext[rng.choice(tuple(MATCHES))].append(label)
        for leaves in ext.values():
            rng.shuffle(leaves)
        mirrored = {MATCHES[slot]: leaves.copy() for slot, leaves in ext.items()}
        rows = displayed_triples(extend(CORE, ext))
        assert rows == displayed_triples(extend(MIRROR, mirrored))
        for slot, leaves in mirrored.items():
            if len(leaves) >= 2:
                leaves[:2] = reversed(leaves[:2])
                assert rows != displayed_triples(extend(MIRROR, mirrored))
                leaves[:2] = reversed(leaves[:2])
    # A non-singleton graft is a pendant substitution at a representative.
    one = extend(CORE, {(ROOT, P): [4, 5], (U, C): [6]})
    two = extend(MIRROR, {(ROOT, Q): [4, 5], (S, C): [6]})
    for graph in (one, two):
        graft_three(graph, 4, 7, 8)
        graft_three(graph, 6, 9, 10)
        assert is_normal(graph)
    assert displayed_triples(one) == displayed_triples(two)
    two = relabel(two, {4: 8, 8: 4})
    assert displayed_triples(one) != displayed_triples(two)
    print('PASS: 26 one-leaf masks, 169 pairings, 125 multi-leaf extensions and two tree grafts')


def graft_three(graph, anchor, x, y):
    parent, = (v for v, children in graph.items() if anchor in children)
    low = min(graph) - 1
    graph[parent].remove(anchor)
    graph[parent].add(low)
    graph[low] = {anchor, low - 1}
    graph[low - 1] = {x, y}
    graph[x] = set()
    graph[y] = set()


def bottom_up(graph):
    incoming = parents_of(graph)
    waiting = {v: len(children) for v, children in graph.items()}
    ready = [v for v, degree in waiting.items() if degree == 0]
    order = []
    while ready:
        v = ready.pop()
        order.append(v)
        for p in incoming[v]:
            waiting[p] -= 1
            if waiting[p] == 0:
                ready.append(p)
    return order


def reachability(graph, order):
    reach = {}
    for v in order:
        reach[v] = graph[v].union(*(reach[w] for w in graph[v]))
    return reach


def is_normal(graph):
    parents = parents_of(graph)
    order = bottom_up(graph)
    if len(order) != len(graph):
        return False
    roots = [v for v in graph if not parents[v]]
    if len(roots) != 1 or len(graph[roots[0]]) != 2:
        return False
    if any((len(ps), len(graph[v])) not in {(1, 0), (1, 2), (2, 1)}
           for v, ps in parents.items() if v != roots[0]):
        return False
    retics = {v for v in graph if len(parents[v]) == 2}
    if any(children and children <= retics for children in graph.values()):
        return False
    reach = reachability(graph, order)
    # Every non-tree shortcut must have its head at a reticulation.
    for v in retics:
        a, b = parents[v]
        if a in reach[b] or b in reach[a]:
            return False
    return True


def near_status(graph):
    parents = parents_of(graph)
    retics = {v for v in graph if len(parents[v]) == 2}
    if len(retics) < 2:
        return False, False, False
    reach = reachability(graph, bottom_up(graph))
    stack = any(y in retics for r in retics for c in graph[r] for y in graph[c])
    comparable = False
    noncomparable = False
    for p, children in graph.items():
        if len(parents[p]) != 1:
            continue
        for v in children & retics:
            for c in children - retics:
                for w in graph[c] & retics:
                    if w in reach[v] or v in reach[w]:
                        comparable = True
                    else:
                        noncomparable = True
    return comparable, noncomparable, stack


def canonical(graph):
    leaves = sorted(v for v, children in graph.items() if not children)
    index = {v: i for i, v in enumerate(leaves)}
    code = []
    remaining = set(graph) - set(leaves)
    while remaining:
        ready = sorted((tuple(sorted(index[c] for c in graph[v])), v)
                       for v in remaining if graph[v] <= index.keys())
        assert ready
        assert len({children for children, _ in ready}) == len(ready)
        for children, v in ready:
            index[v] = len(index)
            code.append(children)
        remaining.difference_update(v for _, v in ready)
    return len(leaves), tuple(code)


def lift(graph, a, b, donor):
    """Reverse a normal cherry or reticulated cherry reduction."""
    result = {v: children.copy() for v, children in graph.items()}
    parent_a, = (p for p, children in graph.items() if a in children)
    inner = min(result) - 1
    result[parent_a].remove(a)
    result[parent_a].add(inner)
    result[b] = set()
    if donor is None:
        result[inner] = {a, b}
    else:
        u, v = donor
        assert (u, v) != (parent_a, a)
        result[u].remove(v)
        result[u].add(inner - 1)
        result[inner] = {a, inner - 2}
        result[inner - 1] = {v, inner - 2}
        result[inner - 2] = {b}
    return result


@lru_cache(None)
def enumerate_normal(n):
    if n == 2:
        return {-1: {0, 1}, 0: set(), 1: set()},
    found = {}
    for b in range(n):
        for lower in enumerate_normal(n - 1):
            labels = {u: u + 1 for u in lower if u >= b}
            renamed = relabel(lower, labels)
            reticulation_count = (len(lower) - 2 * (n - 1) + 1) // 2
            donors = [None]
            if reticulation_count < 2:
                donors.extend((u, v) for u, children in renamed.items() for v in children)
            for a in set(range(n)) - {b}:
                for donor in donors:
                    if donor is not None and donor[1] == a:
                        continue
                    new = lift(renamed, a, b, donor)
                    if is_normal(new):
                        found.setdefault(canonical(new), new)
    return tuple(found.values())


def run_census(max_n):
    expected = {3: (6, 6, 0), 4: (117, 69, 0),
                5: (3270, 1170, 120), 6: (93105, 30285, 4680)}
    targets = [extend(CORE, {slot: [4]}) for slot in [(V, S), (S, U)]]
    target_by_signature = {displayed_triples(g): canonical(g) for g in targets}
    assert len(target_by_signature) == 2
    for n in range(3, max_n + 1):
        graphs = enumerate_normal(n)
        seen = set()
        comparable_count = 0
        target_hits = 0
        for graph in graphs:
            comparable, noncomparable, stack = near_status(graph)
            rows = displayed_triples(graph) if n == 5 or not (noncomparable or stack) else None
            if n == 5 and rows in target_by_signature:
                assert canonical(graph) == target_by_signature[rows]
                target_hits += 1
            if noncomparable or stack:
                continue
            assert rows not in seen
            seen.add(rows)
            comparable_count += comparable
        assert (len(graphs), len(seen), comparable_count) == expected[n]
        if n == 5:
            assert target_hits == 2
        print(f'PASS: n={n}, {len(graphs)} networks, {len(seen)} eligible signatures, '
              f'{comparable_count} with comparable near-siblings', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--census', type=int, choices=range(3, 7))
    args = parser.parse_args()
    check_extensions()
    if args.census:
        run_census(args.census)
