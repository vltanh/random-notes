#!/usr/bin/env python3
"""Exact rooted and root-suppressed CFN witnesses with equal pair summaries.

This independently enumerates both full laws and their displayed quartets.
It verifies a population-pair-summary obstruction, not nonidentifiability
from full site patterns or from the fluctuations of empirical summaries.
No Lean compilation is invoked.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'code'))
from calibrate import network_law

BITS = (0, 1)
PATTERNS = tuple(product(BITS, repeat=4))
PAIRS = tuple(combinations(range(4), 2))


def kernel(t, x, y):
    return (1 + t) / 2 if x == y else (1 - t) / 2


def triangle_law(a, b, c, e, g, p):
    law = {}
    for s in PATTERNS:
        law[s] = sum(
            Q(1, 2) * kernel(a, A, B)
            * (g * kernel(b, B, C) + (1 - g) * kernel(c, A, C))
            * kernel(e, C, H) * kernel(p[0], A, s[0])
            * kernel(p[1], B, s[1]) * kernel(p[2], H, s[2])
            * kernel(p[3], H, s[3])
            for A, B, C, H in product(BITS, repeat=4))
    return law


def rooted_triangle_law(root_a, root_b, b, c, e, g, p):
    law = {}
    for s in PATTERNS:
        law[s] = sum(
            Q(1, 2) * kernel(root_a, R, A) * kernel(root_b, R, B)
            * (g * kernel(b, B, C) + (1 - g) * kernel(c, A, C))
            * kernel(e, C, H) * kernel(p[0], A, s[0])
            * kernel(p[1], B, s[1]) * kernel(p[2], H, s[2])
            * kernel(p[3], H, s[3])
            for R, A, B, C, H in product(BITS, repeat=5))
    return law


def rooted_sunlet_law(root_a, root_b, b, c, d, g, p):
    law = {}
    for s in PATTERNS:
        law[s] = sum(
            Q(1, 2) * kernel(root_a, R, A) * kernel(root_b, R, B)
            * kernel(b, B, C)
            * (g * kernel(c, C, D) + (1 - g) * kernel(d, A, D))
            * kernel(p[0], A, s[0]) * kernel(p[1], B, s[1])
            * kernel(p[2], C, s[2]) * kernel(p[3], D, s[3])
            for R, A, B, C, D in product(BITS, repeat=5))
    return law


def swap_middle(law):
    return {s: law[s[0], s[2], s[1], s[3]] for s in PATTERNS}


def correlations(law):
    return tuple(sum(prob if s[i] == s[j] else -prob
                     for s, prob in law.items()) for i, j in PAIRS)


def fourth_moment(law):
    return sum(prob if sum(s) % 2 == 0 else -prob for s, prob in law.items())


def pair_marginal(law, i, j, x, y):
    return sum(prob for s, prob in law.items() if s[i] == x and s[j] == y)


def products(r):
    return r[0] * r[5], r[2] * r[3], r[1] * r[4]


def displayed_quartet(edges, leaf_labels):
    """Find the unique nontrivial split of a displayed quartet tree."""
    splits = set()
    all_leaves = frozenset(leaf_labels.values())
    for cut_index, (start, _) in enumerate(edges):
        seen, stack = set(), [start]
        while stack:
            vertex = stack.pop()
            if vertex in seen:
                continue
            seen.add(vertex)
            for edge_index, (left, right) in enumerate(edges):
                if edge_index == cut_index:
                    continue
                if left == vertex:
                    stack.append(right)
                if right == vertex:
                    stack.append(left)
        left = frozenset(leaf_labels[v] for v in seen if v in leaf_labels)
        if len(left) == 2:
            right = all_leaves - left
            split = tuple(sorted((tuple(sorted(left)), tuple(sorted(right)))))
            splits.add(split)
    assert len(splits) == 1
    return next(iter(splits))


def split_text(split):
    return '|'.join(''.join(map(str, side)) for side in split)


def main():
    triangle_params = (Q(1, 144), Q(28, 29), Q(28, 29), Q(6, 7), Q(1, 2))
    triangle_p = (Q(6, 7), Q(6, 7), Q(1, 10), Q(1, 10))
    sunlet_params = (Q(1, 7), Q(1, 7), Q(7, 25), Q(7, 25), Q(1, 2))
    sunlet_p = (Q(1, 2),) * 4
    assert all(0 < x < 1 for x in triangle_params + triangle_p
               + sunlet_params + sunlet_p + (Q(1, 12), Q(2, 7)))

    triangle = triangle_law(*triangle_params, triangle_p)
    rooted_triangle = rooted_triangle_law(Q(1, 12), Q(1, 12),
                                         *triangle_params[1:], triangle_p)
    sunlet = swap_middle(network_law(*sunlet_params, sunlet_p))
    rooted_sunlet = swap_middle(rooted_sunlet_law(Q(1, 2), Q(2, 7),
                                                 *sunlet_params[1:], sunlet_p))
    assert triangle == rooted_triangle
    assert sunlet == rooted_sunlet
    for law in (triangle, sunlet):
        assert sum(law.values()) == 1 and min(law.values()) > 0
        for i, x in product(range(4), BITS):
            assert sum(prob for s, prob in law.items() if s[i] == x) == Q(1, 2)

    common = (Q(1, 196), Q(1, 28), Q(1, 28), Q(1, 28), Q(1, 28), Q(1, 100))
    assert correlations(triangle) == correlations(sunlet) == common
    pair_cells = 0
    for pair_index, (i, j) in enumerate(PAIRS):
        for x, y in product(BITS, repeat=2):
            assert pair_marginal(triangle, i, j, x, y) == \
                pair_marginal(sunlet, i, j, x, y) == \
                Q(1, 2) * kernel(common[pair_index], x, y)
            pair_cells += 1
    assert products(common) == (Q(1, 19600), Q(1, 784), Q(1, 784))
    assert fourth_moment(triangle) == Q(1, 19600)
    assert fourth_moment(sunlet) == Q(1, 400)
    assert triangle != sunlet

    triangle_base = [('R', 'A'), ('R', 'B'), ('A', 'L0'), ('B', 'L1'),
                     ('C', 'H'), ('H', 'L2'), ('H', 'L3')]
    triangle_labels = {f'L{i}': i for i in range(4)}
    triangle_profile = {displayed_quartet(triangle_base + [parent], triangle_labels)
                        for parent in (('B', 'C'), ('A', 'C'))}
    sunlet_base = [('R', 'A'), ('R', 'B'), ('B', 'C'),
                   ('A', 'L0'), ('B', 'L1'), ('C', 'L2'), ('D', 'L3')]
    sunlet_labels = {'L0': 0, 'L1': 2, 'L2': 1, 'L3': 3}
    sunlet_profile = {displayed_quartet(sunlet_base + [parent], sunlet_labels)
                      for parent in (('C', 'D'), ('A', 'D'))}
    assert triangle_profile == {((0, 1), (2, 3))}
    assert sunlet_profile == {((0, 2), (1, 3)), ((0, 3), (1, 2))}

    # Check the generic triangle formulas on independent, non-witness inputs.
    generic_cases = 0
    for a, g in product((Q(1, 5), Q(1, 2), Q(4, 5)),
                        (Q(1, 7), Q(1, 2), Q(6, 7))):
        b, c, e = Q(2, 3), Q(3, 4), Q(4, 5)
        p = (Q(1, 3), Q(2, 5), Q(3, 5), Q(5, 6))
        law = triangle_law(a, b, c, e, g, p)
        u, v = g * a * b + (1 - g) * c, g * b + (1 - g) * a * c
        expected = (p[0]*p[1]*a, p[0]*e*p[2]*u, p[0]*e*p[3]*u,
                    p[1]*e*p[2]*v, p[1]*e*p[3]*v, p[2]*p[3])
        assert correlations(law) == expected
        assert sum(law.values()) == 1 and min(law.values()) > 0
        assert fourth_moment(law) == products(expected)[0]
        assert fourth_moment(law) - max(products(expected)) <= 0
        generic_cases += 1

    report = dict(
        status='passed', arithmetic='exact rational', rooted_laws=2,
        positive_normalized_site_patterns_per_law=16,
        equal_two_taxon_probability_cells=pair_cells,
        generic_triangle_formula_cases=generic_cases,
        common_correlations=list(map(str, common)),
        common_products=list(map(str, products(common))),
        triangle_fourth_moment=str(fourth_moment(triangle)),
        sunlet_fourth_moment=str(fourth_moment(sunlet)),
        triangle_profile=sorted(map(split_text, triangle_profile)),
        sunlet_profile=sorted(map(split_text, sunlet_profile)),
        full_laws_differ=True,
        scope='exact population pair summaries; not full site-law nonidentifiability',
        lean_compilation='not run',
        full_laws={
            'triangle': {''.join(map(str, s)): str(p) for s, p in triangle.items()},
            'sunlet': {''.join(map(str, s)): str(p) for s, p in sunlet.items()}})
    (ROOT / 'checks/collision_results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'full_laws'}, indent=2))


if __name__ == '__main__':
    main()
