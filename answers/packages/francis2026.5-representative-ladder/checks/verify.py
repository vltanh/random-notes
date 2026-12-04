#!/usr/bin/env python3
"""Verify the ladder witness table, finite scores and greedy relabelling."""
from collections import deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, isqrt
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from representative import caterpillar, choose_slots, fit, ladder, ladder_count, relabel, single_gall


def graph_parents(graph):
    parents = {v: [] for v in graph}
    for u, children in graph.items():
        for v in children:
            parents[v].append(u)
    return parents


def normal(graph, n):
    parents = graph_parents(graph)
    roots = [v for v, ps in parents.items() if not ps]
    if len(roots) != 1:
        return False
    root, = roots
    if n == 1:
        return graph == {0: []}
    retics = {v for v, ps in parents.items() if len(ps) == 2}
    if len(graph[root]) != 2 or {v for v, cs in graph.items() if not cs} != set(range(n)):
        return False
    for v, children in graph.items():
        if v != root and (len(parents[v]), len(children)) not in {(1, 0), (1, 2), (2, 1)}:
            return False
        if children and set(children) <= retics:
            return False
    pending = {v: len(ps) for v, ps in parents.items()}
    ready = deque([root])
    order = []
    while ready:
        u = ready.popleft()
        order.append(u)
        for v in graph[u]:
            pending[v] -= 1
            if not pending[v]:
                ready.append(v)
    if len(order) != len(graph):
        return False
    reach = {}
    for u in reversed(order):
        reach[u] = set(graph[u]).union(*(reach[v] for v in graph[u]))
    return all(a not in reach[b] and b not in reach[a] for a, b in (parents[v] for v in retics))


def all_triplets(n):
    for a, b, c in combinations(range(n), 3):
        yield (a, b, c)
        yield (a, c, b)
        yield (b, c, a)


def switch_signatures(graph, n):
    parents = graph_parents(graph)
    switches = [u for u, ps in parents.items() if len(ps) == 2]
    fixed = {u: ps[0] for u, ps in parents.items() if len(ps) == 1}
    signatures = set()
    for choices in product(*(parents[u] for u in switches)):
        pre = fixed | dict(zip(switches, choices))
        paths = []
        for leaf in range(n):
            chain = [leaf]
            while chain[-1] in pre:
                chain.append(pre[chain[-1]])
            paths.append(tuple(reversed(chain)))
        depth = {}
        for a, b in combinations(range(n), 2):
            shared = 0
            for u, v in zip(paths[a], paths[b]):
                if u != v:
                    break
                shared += 1
            depth[a, b] = shared
        for a, b, c in combinations(range(n), 3):
            signatures.add(max((depth[x, y], (x, y, z))
                               for x, y, z in ((a, b, c), (a, c, b), (b, c, a)))[1])
    return signatures


def verify_templates():
    cases = [(ladder([1] * s, [1] * s), s) for s in range(1, 5)]
    cases += [(ladder([3, 2, 3], [2, 5, 4]), 3)]
    for n in range(3, 10):
        cases.extend((single_gall(n, b), 0) for b in range(1, n - 1))
    focals = 0
    witnessed = 0
    for graph, s in cases:
        n = len(graph.kinds)
        assert normal(graph.arcs, n)
        assert len(graph.right) == (2 * s + 1 if s else 1)
        actual = switch_signatures(graph.arcs, n)
        certified = {row for row in all_triplets(n) if graph.certified(*row)}
        assert len(certified) == graph.bound
        assert certified <= actual
        if not s:
            assert certified == actual
        witnessed += len(certified)
        for a, b, c in combinations(range(n), 3):
            i, j, k = (graph.slots[t] for t in (a, b, c))
            if min(i, j, k) < 0 or len({i, j, k}) != 3:
                continue
            types = {graph.kinds[t] for t in (a, b, c)}
            if len(types) > 1:
                assert all(row in actual for row in ((a, b, c), (a, c, b), (b, c, a)))
                focals += 1
    print(f'PASS: {len(cases)} normal templates, {witnessed} witnessed rows and {focals} mixed triples')


def direct_label_choice(template, weights):
    """Small-instance cross-check by enumerating each conditional permutation."""
    n = len(template.kinds)
    pos = {}
    for s in range(n):
        unassigned = sorted(set(range(n)) - pos.keys())
        scores = []
        for candidate in unassigned:
            left = [t for t in unassigned if t != candidate]
            value = 0
            for completion in permutations(range(s + 1, n)):
                assign = pos | {candidate: s} | dict(zip(left, completion))
                value += sum(w for (a, b, c), w in weights.items()
                             if template.certified(assign[a], assign[b], assign[c]))
            scores.append((value, -candidate))
        pos[-max(scores)[1]] = s
    return [pos[i] for i in range(n)]


def verify_weights():
    rng = random.Random(20261204)
    examples = [caterpillar(5), single_gall(6, 2), ladder([1], [1])]
    count = 0
    for template in examples:
        n = len(template.kinds)
        for _ in range(8):
            weights = {row: rng.randint(1, 11) for row in rng.sample(list(all_triplets(n)), 12)}
            assert relabel(template, weights) == direct_label_choice(template, weights)
            count += 1
    for n in (1, 2, 3, 8, 20, 40, 75):
        rows = list(all_triplets(n))
        selected = rng.sample(rows, min(75, len(rows)))
        result = fit(n, [(*row, str(Fraction(rng.randint(1, 13), rng.randint(1, 4))))
                         for row in selected])
        assert normal(result['children'], n)
        assert Fraction(result['certified_weight']) >= Fraction(result['guaranteed_ratio']) * Fraction(
            result['input_weight'])
    print(f'PASS: {count} direct relabelling cross-checks and seven weighted graph fits')


def verify_finite_bound():
    for n in range(25, 3000):
        s = isqrt(n)
        bulk = n - s - 3
        first = isqrt(2 * bulk * bulk) - bulk
        def split(total):
            return [total // s + (i < total % s) for i in range(s)]
        score = Fraction(ladder_count(n, split(first), split(bulk - first)), 3 * comb(n, 3))
        # 8856/10000 is strictly less than (4 sqrt(2) - 3)/3.
        assert score >= Fraction(8856, 10000) - Fraction(3 * (s + 3), n) - Fraction(3, s) - Fraction(5, bulk)
    for n in (100, 1000, 100000):
        a, b = choose_slots(n)
        ratio = Fraction(ladder_count(n, a, b), 3 * comb(n, 3))
        print(f'n={n}: r={2 * len(a) + 1}, certified {float(ratio):.6f} of input weight')


if __name__ == '__main__':
    verify_templates()
    verify_weights()
    verify_finite_bound()
