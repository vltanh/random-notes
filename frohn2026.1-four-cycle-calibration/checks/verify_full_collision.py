#!/usr/bin/env python3
"""Exact CFN full-law collision checks; this does not compile Lean."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

BITS = (0, 1)
PATTERNS = list(product(BITS, repeat=4))


def kernel(t, x, y):
    return (1 + t if x == y else 1 - t) / 2


def triangle_law(a, b, c, e, g, p):
    result = {}
    for s in PATTERNS:
        result[s] = sum((
            F(1, 2) * kernel(a, A, B)
            * (g * kernel(b, B, C) + (1 - g) * kernel(c, A, C))
            * kernel(e, C, H) * kernel(p[0], A, s[0])
            * kernel(p[1], B, s[1]) * kernel(p[2], H, s[2])
            * kernel(p[3], H, s[3])
            for A, B, C, H in product(BITS, repeat=4)
        ), F(0))
    return result


def rooted_triangle_law(root_left, root_right, b, c, e, g, p):
    result = {}
    for s in PATTERNS:
        result[s] = sum((
            F(1, 2) * kernel(root_left, R, A) * kernel(root_right, R, B)
            * (g * kernel(b, B, C) + (1 - g) * kernel(c, A, C))
            * kernel(e, C, H) * kernel(p[0], A, s[0])
            * kernel(p[1], B, s[1]) * kernel(p[2], H, s[2])
            * kernel(p[3], H, s[3])
            for R, A, B, C, H in product(BITS, repeat=5)
        ), F(0))
    return result


def star_law(alpha):
    return {s: sum((
        F(1, 2) * kernel(alpha[0], R, s[0]) * kernel(alpha[1], R, s[1])
        * kernel(alpha[2], R, s[2]) * kernel(alpha[3], R, s[3])
        for R in BITS
    ), F(0)) for s in PATTERNS}


def swap_middle(values):
    return values[0], values[2], values[1], values[3]


def relabel_law(law):
    return {s: law[swap_middle(s)] for s in PATTERNS}


def family(alpha):
    t = (1 + max(alpha[0], alpha[1])) / 2
    r = (1 + t) ** 2 / (2 * (1 + t * t))
    e = 4 * t / (1 + t) ** 2
    p = (alpha[0] / t, alpha[1] / t, alpha[2], alpha[3])
    parameters = (t * t, r, r, e, F(1, 2), *p, t, t)
    assert all(0 < v < 1 for v in parameters)
    U = r * (1 + t * t) / 2
    assert e * U == t
    return (t * t, r, r, e, F(1, 2), p), t


def probability_law(law):
    assert sum(law.values()) == 1
    assert min(law.values()) > 0


def main():
    count_difference = 0
    for j in range(12):
        a, b, c, e, g = [F(1 + (j + d) % 6, 7) for d in range(5)]
        p = tuple(F(1 + (2 * j + d) % 6, 7) for d in range(4))
        U, V = g * a * b + (1 - g) * c, g * b + (1 - g) * a * c
        L = triangle_law(a, b, c, e, g, p)
        S = star_law((p[0] * e * U, p[1] * e * V, p[2], p[3]))
        for s in PATTERNS:
            signs = tuple(1 if x == 0 else -1 for x in s)
            difference = (p[0] * p[1] / 16) * (a - e * e * U * V)
            difference *= signs[0] * signs[1] * (1 + p[2] * p[3] * signs[2] * signs[3])
            assert L[s] - S[s] == difference
            count_difference += 1

    count_family = 0
    for alpha in product((F(1, 5), F(1, 2), F(2, 3)), repeat=4):
        args, t = family(alpha)
        L = triangle_law(*args)
        S = star_law(alpha)
        other_args, _ = family(swap_middle(alpha))
        other = relabel_law(triangle_law(*other_args))
        probability_law(L)
        assert L == S == other
        count_family += 1

    nonuniform = (F(1, 5), F(1, 3), F(1, 2), F(2, 3))
    args, t = family(nonuniform)
    rooted_family = rooted_triangle_law(t, t, *args[1:])
    assert rooted_family == triangle_law(*args) == star_law(nonuniform)

    p = (F(4, 5), F(4, 5), F(1, 10), F(1, 10))
    L = triangle_law(F(1, 64), F(64, 65), F(64, 65), F(1, 4), F(1, 2), p)
    rooted = rooted_triangle_law(F(1, 8), F(1, 8), F(64, 65), F(64, 65), F(1, 4), F(1, 2), p)
    S = star_law((F(1, 10),) * 4)
    other = relabel_law(L)
    probability_law(L)
    assert L == rooted == S == other

    count_alignments = 0
    for k in (0, 1, 2):
        for data in product(PATTERNS, repeat=k):
            x, y = F(1), F(1)
            for site in data:
                x *= L[site]
                y *= other[site]
            assert x == y
            count_alignments += 1

    success_zero = sum(v for s, v in L.items() if s[0] == 0)
    success_one = sum(v for s, v in L.items() if s[0] == 1)
    assert success_zero == success_one == F(1, 2)

    result = {
        'status': 'passed', 'arithmetic': 'exact rational',
        'generic_difference_pattern_checks': count_difference,
        'positive_star_family_cases': count_family,
        'family_and_relabeling_pattern_checks': 2 * 16 * count_family,
        'nonuniform_rooted_family_checks': 16,
        'rational_rooted_witness_checks': 16,
        'finite_alignment_likelihood_checks': count_alignments,
        'rational_witness': {
            'AB': '1/64', 'BC_AC': '64/65', 'CH': '1/4', 'gamma': '1/2',
            'pendants': ['4/5', '4/5', '1/10', '1/10'],
            'root_fidelities': ['1/8', '1/8'],
            'common_star_pendants': ['1/10'] * 4,
            'minimum_pattern_probability': str(min(L.values())),
            'probability_0000': str(L[(0, 0, 0, 0)]),
            'different_profiles': ['01|23', '02|13'],
            'identical_full_CFN_laws': True,
            'identical_all_iid_alignment_laws': 'proved by equality of site-law products',
        },
        'two_label_half_error_bound_attained': True,
        'scope': 'CFN only; no generic-identifiability, JC full-law, or arbitrary-network reduction claim',
        'lean_compilation': 'not run',
    }
    path = Path(__file__).with_name('full_collision_results.json')
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
