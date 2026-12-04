#!/usr/bin/env python3
"""Exact rational checks for the minimax tree-placement summaries."""

from fractions import Fraction as F
from itertools import product
from random import Random

from jplace import parse_edges, summarize
from robust import MetricTree, capped, region_bounds, uncapped, vertex


def grid(tree, denominator):
    points = {vertex(u) for u in tree.adj}
    for u, neighbors in tree.adj.items():
        for v, length in neighbors.items():
            if u < v:
                points.update(tree.at_distance(u, v, length * F(j, denominator))
                              for j in range(1, denominator))
    return points


def uncapped_checks():
    rng = Random(178457)
    checked = 0
    switches = 0
    for case in range(160):
        n = rng.randrange(2, 12)
        tree = MetricTree((u, rng.randrange(u), F(rng.randrange(1, 16), 3)) for u in range(1, n))
        support = rng.sample(range(n), rng.randrange(1, n + 1))
        counts = {u: rng.randrange(1, 8) for u in rng.sample(range(n), rng.randrange(1, n + 1))}
        denominator = sum(counts.values())
        posterior = {u: F(w, denominator) for u, w in counts.items()}
        residual = F(rng.randrange(10), 10)
        known = {u: (1 - residual) * w for u, w in posterior.items()}
        ans = uncapped(tree, known, residual, support)
        distances = {u: tree.walk(u)[2] for u in tree.adj}
        diameter = max(distances[u][v] for u in support for v in support)
        assert ans.diameter == diameter
        center_tree, center = tree.split(ans.center)
        _, _, center_distances = center_tree.walk(center)
        all_points = grid(tree, 6) | {ans.center, ans.representative}
        for p in all_points:
            f = max(tree.point_dist(p, distances[u]) for u in support)
            if p == ans.center:
                dc = 0
            elif p.u == p.v:
                dc = center_distances[p.u]
            else:
                dc = (min(center_distances[p.u] + p.offset,
                          center_distances[p.v] + tree.adj[p.u][p.v] - p.offset)
                      if p.u != ans.center.u or p.v != ans.center.v
                      else abs(p.offset - ans.center.offset))
            assert f == dc + diameter / 2, (case, p)

        def risks(point):
            fixed = sum(w * tree.point_dist(point, distances[u]) for u, w in known.items())
            options = [fixed + residual * tree.point_dist(point, distances[v]) for v in support]
            return min(options), max(options)

        assert risks(ans.representative) == (ans.lower_risk, ans.upper_risk)
        assert min(risks(p)[1] for p in all_points) == ans.upper_risk
        critical = [u for _, _, u in ans.transitions]
        assert all(a >= b for a, b in zip(critical, critical[1:])), ans.transitions
        for near, far, u in ans.transitions:
            definite = {v: (1 - u) * w for v, w in posterior.items()}
            root = uncapped(tree, definite, u, support)
            def cost(p):
                return sum(w * tree.point_dist(p, distances[v]) for v, w in definite.items()) + u * max(
                    tree.point_dist(p, distances[v]) for v in support)
            assert cost(near) == cost(far) == root.upper_risk
            switches += 1
        checked += len(all_points)
    print(f'160 trees, {checked} exact diameter identities and {switches} sensitivity breakpoints')


def capped_checks():
    rng = Random(329193)
    evaluations = 0
    for _ in range(75):
        n = rng.randrange(2, 7)
        tree = MetricTree((u, rng.randrange(u), rng.randrange(1, 5)) for u in range(1, n))
        d = {u: tree.walk(u)[2] for u in range(n)}
        k = rng.randrange(2, 5)
        supports = [rng.sample(range(n), rng.randrange(1, 3)) for _ in range(k)]
        caps = [rng.randrange(1, 5) for _ in range(k)]
        rest = rng.randrange(min(sum(caps), 5) + 1)
        known = {rng.randrange(n): F(5 - rest, 5)}
        groups = [(e, F(w, 5)) for e, w in zip(supports, caps)]
        optimum, robust, _ = capped(tree, known, F(rest, 5), groups)
        allocations = [p for p in product(*(range(w + 1) for w in caps)) if sum(p) == rest]
        scenarios = [(w, ends) for w in allocations for ends in product(*supports)]
        # All candidate crossing midpoints are half-integral on integer-length edges.
        dense = {vertex(u) for u in tree.adj}
        for u, edges in tree.adj.items():
            for v, length in edges.items():
                if u < v:
                    dense.update(tree.at_distance(u, v, F(j, 2)) for j in range(1, int(2*length)))
        assert optimum in dense
        found = {}
        for p in dense:
            dist = {u: tree.point_dist(p, d[u]) for u in d}
            fixed = sum(w * dist[u] for u, w in known.items())
            found[p] = fixed + max(sum(F(w, 5) * dist[u] for w, u in zip(weights, ends))
                                    for weights, ends in scenarios)
            evaluations += len(scenarios)
        assert robust == found[optimum] == min(found.values())
        inside = set(rng.sample(range(n), rng.randrange(n + 1)))
        reported = sum(w for u, w in known.items() if u in inside)
        observed = [reported + sum(F(w, 5) for w, u in zip(weights, ends) if u in inside)
                    for weights, ends in scenarios]
        assert region_bounds(reported, F(rest, 5), groups, inside) == (min(observed), max(observed))
    line = MetricTree([(0, 1, 4)])
    p, value, _ = capped(line, {0: F(1, 5)}, F(4, 5), [((0,), F(3, 5)), ((1,), F(4, 5))])
    assert p.offset == 2 and value == 2
    print(f'75 capped optima checked against {evaluations} full endpoint/allocation scenarios')


def adapter_checks():
    x = {
        'tree': "[&R] ('A'' x':1{7},B:3{8},C:0{9})",
        'fields': ['likelihood', 'edge_num', 'distal_length', 'pendant_length', 'like_weight_ratio'],
        'placements': [{'nm': [['q1', 2]], 'p': [[-5, 7, F(1, 2), 0, F(2, 5)],
                                                [-8, 8, 1, 0, F(3, 5)]]}],
    }
    assert set(parse_edges(x['tree'])) == {7, 8, 9}
    z = summarize(x, 'q1', F(1, 4), top=1)
    assert z['retained_weight'] == 0.45 and z['omitted_weight'] == 0.55
    assert z['representative'] == z['possible_support_center']
    all_rows = summarize(x, 'q1')
    assert all_rows['representative'] == {'edge_num': 8, 'distal_length': 1.0}
    assert all_rows['best_case_distance'] == all_rows['worst_case_distance'] == 1.0
    assert parse_edges("(A:0{1},B:1{2}){3};;")[3][2] == 0
    print('jplace edge tokens, field order, multiplicity, zero edges and explicit censoring checked')


if __name__ == '__main__':
    uncapped_checks()
    capped_checks()
    adapter_checks()
