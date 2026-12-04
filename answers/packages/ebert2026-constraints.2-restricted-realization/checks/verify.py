#!/usr/bin/env python3
"""Compare the tree construction and binary hardness fixtures to direct LCAs."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from restricted_realization import (
    closure_reduction, equality_reduction, forced, lane_tree, realize, solve_modes,
)


def partitions(items):
    if not items:
        yield ()
        return
    x, *rest = items
    for p in partitions(rest):
        yield ((x,), *p)
        for i, block in enumerate(p):
            yield p[:i] + ((x, *block),) + p[i + 1:]


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    return tuple(subtrees for p in partitions(labels) if len(p) > 1
                 for subtrees in product(*(trees(tuple(sorted(c))) for c in p)))


def adjacency(tree):
    graph = {}

    def add(t):
        if isinstance(t, int):
            graph[t] = []
            return t
        child = [add(c) for c in t]
        v = min(0, *graph) - 1
        graph[v] = child
        return v

    add(tree)
    return graph


def ancestor_profile(graph, pairs):
    """Direct tree LCA lookup using vertex-to-root chains."""
    parent = {v: u for u, children in graph.items() for v in children}
    chains = {}
    for v in graph:
        chain = [v]
        u = v
        while u in parent:
            u = parent[u]
            chain.append(u)
        chains[v] = tuple(chain)
    lca = {p: next(v for v in chains[p[0]] if v in chains[p[1]]) for p in pairs}
    return {(p, q): ('eq' if lca[p] == lca[q] else
                     'lt' if lca[q] in chains[lca[p]] else 'not_le')
            for p in pairs for q in pairs}


def comparison_holds(mode, observed):
    match mode:
        case 'eq' | 'lt' | 'not_le':
            return mode == observed
        case 'not_lt':
            return observed != 'lt'
        case _:
            raise ValueError(f'unexpected mode {mode}')


def direct_required_modes(R, F, forbidden_type, strict_required):
    """Normalize via repeated pair reachability, separate from the SCC algorithm."""
    adj = {}
    for p, q in R:
        adj.setdefault(p, set()).add(q)
        adj.setdefault(q, set())
    result = []
    for p, q in R:
        visited = {q}
        todo = [q]
        while todo:
            u = todo.pop()
            new = adj[u] - visited
            todo.extend(new)
            visited.update(new)
        result.append(('lt' if strict_required or p not in visited else 'eq', p, q))
    return result + [('not_le' if forbidden_type == 'weak' else 'not_lt', p, q) for p, q in F]


def feasible(profile, modes):
    return all(comparison_holds(mode, profile[p, q]) for mode, p, q in modes)


def compare_catalogue():
    rng = random.Random(20261204)
    check_count = 0
    force_count = 0
    for n, total in enumerate((1, 1, 4, 26, 236), 1):
        candidates = trees(tuple(range(n)))
        assert len(candidates) == total
        pairs = tuple(combinations_with_replacement(range(n), 2))
        profiles = [ancestor_profile(adjacency(t), pairs) for t in candidates]
        rows = [(p, q) for p in pairs for q in pairs]
        for _ in range(120):
            R = rng.choices(rows, k=rng.randrange(6))
            F = rng.choices(rows, k=rng.randrange(6))
            forbidden_type = rng.choice(('strict', 'weak', 'strict-lca'))
            strict_required = rng.choice((True, False))
            modes = direct_required_modes(R, F, forbidden_type, strict_required)
            wanted = [p for p in profiles if feasible(p, modes)]
            answer = realize(n, R, F, forbidden_mode=forbidden_type, strict_required=strict_required)
            assert (answer is not None) == bool(wanted)
            if answer is not None:
                assert ancestor_profile(answer, pairs) in wanted
                p, q = rng.choice(rows)
                for weak in (False, True):
                    inferred = forced(n, R, F, p, q, forbidden_mode=forbidden_type,
                                      strict_required=strict_required, weak=weak)
                    actual = all(obs[p, q] in (('lt', 'eq') if weak else ('lt',)) for obs in wanted)
                    assert inferred == actual
                    force_count += 1
            check_count += 1
        for _ in range(40):
            mixed = [(rng.choice(('lt', 'eq', 'not_lt', 'not_le')), p, q)
                     for p, q in rng.choices(rows, k=rng.randrange(8))]
            candidates = [profile for profile in profiles if feasible(profile, mixed)]
            answer = solve_modes(n, mixed)
            assert (answer is not None) == bool(candidates)
            if answer is not None:
                assert ancestor_profile(answer, pairs) in candidates
            check_count += 1
    print(f'PASS: {check_count} instance and {force_count} closure comparisons '
          'against all 268 labelled rooted trees on one to five leaves')


def compare_reductions():
    count = 0
    formulas = [
        (3, [(0, 1, 2)]),
        (4, [(0, 1, 2), (1, 2, 3)]),
        (4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]),
        (3, [(0, 0, 1), (1, 2, 2)]),
    ]
    for v, clauses in formulas:
        n, R = equality_reduction(v, clauses)
        pairs = {pair for edge in R for pair in edge}
        assert all((q, p) in R for p, q in R)
        modes = [('eq', p, q) for p, q in R]
        model = realize(n, R, [])
        assert ancestor_profile(model, pairs)
        assert len(model[-1]) == n  # The nonbinary star is a witness for every reduction.
        for values in product((0, 1), repeat=v):
            goal = all(sum(values[x] for x in clause) == 1 for clause in clauses)
            any_witness = False
            for aux in product((0, 1), repeat=len(clauses)):
                graph = lane_tree(values + aux)
                assert max(map(len, graph.values())) == 2
                ancestor = ancestor_profile(graph, pairs)
                any_witness |= feasible(ancestor, modes)
                count += 1
            assert any_witness == goal
    print(f'PASS: {count} direct lane-tree checks of the binary equality reduction')


def compare_feasible_closure():
    count = 0
    for v, clauses in ((3, [(0, 1, 2)]),
                       (4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)])):
        n, R, weak, strict = closure_reduction(v, clauses)
        pairs = {p for edge in R for p in edge}
        modes = [('eq', p, q) for p, q in R]
        any_false = False
        any_true = False
        for values in product((0, 1), repeat=v):
            for gate in (0, 1):
                expected = all(sum(values[x] for x in clause) + gate == 1 for clause in clauses)
                if not expected:
                    continue
                aux = [z for a, b, c in clauses for z in (values[a] + values[b], values[c] + gate)]
                graph = lane_tree((*values, gate, *aux))
                assert len([x for x in graph if x >= 0]) == n
                profile = ancestor_profile(graph, pairs)
                assert feasible(profile, modes)
                assert (profile[weak] == 'eq') == bool(gate)
                assert (profile[strict] == 'lt') == bool(gate)
                any_false |= gate == 0
                any_true |= gate == 1
                count += 1
        assert any_true
        assert any_false == (v == 3)
    print(f'PASS: {count} explicit feasible closure witnesses with selector status checked')


if __name__ == '__main__':
    compare_catalogue()
    compare_reductions()
    compare_feasible_closure()
