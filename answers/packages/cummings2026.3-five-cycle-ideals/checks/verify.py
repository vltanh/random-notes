"""Recheck exact maps, denominator cancellations, reflection, and separating witnesses."""

from ast import literal_eval
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from ideals import (COORDINATES, REVERSE, SWAP, a, b, c, d, e, f, g, h, k, s, u,
                    affine_relations, forms, full_generators, graph_and_numerator,
                    known_affine_relations, load_parameterizations,
                    reduced_generators)

PARAMETERS = ROOT / "upstream/fiveCycleParams.m2"
GRAPHS = ROOT / "upstream/fiveCycleGraphs.m2"
EXPECTED = {
    PARAMETERS: "4a31cda1ed2310497f90ad4d57bc608f2daf63441de8cf157b3c403be246cb61",
    GRAPHS: "f6f89640ea989596360606004261f2871e9d98fb09694bb1c16d70bef22b108f",
}


def substitute_coordinates(expressions, parameterization):
    subs = dict(zip(u, parameterization))
    return [sp.expand(p.xreplace(subs)) for p in expressions]


def check_reflections(phi):
    t = sp.Symbol("t_1")
    graphs = literal_eval(GRAPHS.read_text().split("=",1)[1].strip().replace("{","[").replace("}","]"))
    names = dict(zip("ABCDE", "AEDCB"))
    names.update({-1: -1, 0: 0, 1: 4, 2: 3, 3: 2, 4: 1})
    for other, core in REVERSE.items():
        assert {tuple(names[v] for v in edge) for edge in graphs[core]} == {
            tuple(edge) for edge in graphs[other]
        }
        left = [phi[core][u.index(SWAP[symbol])] for symbol in u]
        right = phi[other]
        left_x = sorted(set().union(*(p.free_symbols for p in left)) - {t}, key=str)
        right_x = sorted(set().union(*(p.free_symbols for p in right)) - {t}, key=str)
        for targets in permutations(right_x):
            base = dict(zip(left_x, targets))
            for change_t in (t, 1-t):
                relabel = {**base, t: change_t}
                if all(sp.expand(lhs.xreplace(relabel) - rhs) == 0 for lhs, rhs in zip(left, right)):
                    print(f"im{core} -> im{other}: {relabel}")
                    break
            else:
                continue
            break
        else:
            raise AssertionError(f"failed exact reflection im{core} -> im{other}")


def check_model_reduction(phi):
    t = sp.Symbol("t_1")
    x1, x2, x3, x4, x5 = sp.symbols("x_1:6")
    y = (1 - t)*x5
    z = x1**6
    x = x3
    bb = x4
    n = t * bb * x**3
    last = z*x**3*bb*(t + x**3*bb**2*y)
    source_form = (n+y, bb, t-n, n+bb*y, bb*t-n, t*x-n,
                   bb*t*x-n, n+bb**3*y, last)
    np = (3*t*x2**6*x**3*bb - 2*y*x**6*bb**3)/5
    kp = bb*t*x**3 - 2*np/3 + y*x**6*bb**3/3
    incoming_form = (np+y, bb, t-np, np+bb*y, bb*t-np, t*x-np,
                     bb*t*x-np, np+bb**3*y, kp)
    qq = y*x2**6*bb**3
    vv = t*x1*x2
    arc_form = (y-qq, bb, t+qq, bb*y-qq, bb*t+qq, vv+qq,
                bb**3*y-qq, bb*vv+qq, bb*x2**2*vv+qq)
    for index, expected in ((0, source_form), (4, incoming_form), (5, arc_form)):
        values = substitute_coordinates(forms(index), phi[index])
        assert all(sp.expand(v-w) == 0 for v, w in zip(values, expected)), index


def check_hypersurfaces():
    num0 = reduced_generators(0)[-1]
    num4 = reduced_generators(4)[-1]
    num5 = reduced_generators(5)[-1]
    for equation, value in zip((num0, num4, num5), (24, 128, 16)):
        assert equation.subs({a: 1, b: 1, c: 2, d: 3, f: 4, k: 5}) == value
    print("Reduced affine hypersurface degrees:",
          [sp.Poly(p, *COORDINATES).total_degree() for p in (num0, num4, num5)])


def main():
    for path, digest in EXPECTED.items():
        assert sha256(path.read_bytes()).hexdigest() == digest
    phi = load_parameterizations(PARAMETERS)
    assert set(phi) == set(range(9))
    check_model_reduction(phi)
    check_reflections(phi)
    check_hypersurfaces()
    cases = (0, 3, 4, 5, 7, 8)
    for model in cases:
        affine = known_affine_relations(model)
        assert len(affine_relations(phi[model])) == len(affine) == 6
        lin = sp.Matrix([sp.linear_eq_to_matrix([p], *u)[0].tolist()[0]
                         for p in (*affine, *forms(model))])
        assert lin.det() != 0
        assert all(x == 0 for x in substitute_coordinates(affine, phi[model]))
        coords = substitute_coordinates(forms(model), phi[model])
        graph, numerator = graph_and_numerator(model)
        for relation in (*graph, numerator):
            # Evaluate exactly on the source parametrization. Intermediates
            # stay small because substitutions occur in compressed coordinates.
            # Normalize the polynomial coefficients before multiplying high powers.
            subs = dict(zip(COORDINATES, coords))
            parameters = sorted(set().union(*(p.free_symbols for p in coords)), key=str)
            qs = {symbol: sp.Poly(poly, *parameters) for symbol, poly in subs.items()}

            def poly_eval(expr):
                if expr.is_Number:
                    return sp.Poly(expr, *parameters)
                if expr.is_Symbol:
                    return qs[expr]
                if expr.is_Add:
                    return sum(map(poly_eval, expr.args), sp.Poly(0, *parameters))
                if expr.is_Mul:
                    return sp.prod(map(poly_eval, expr.args))
                base, power = expr.args
                return poly_eval(base)**int(power)

            assert poly_eval(relation).is_zero, (model, relation)
        assert len(full_generators(model)) == 10

    params = sp.symbols('x_1:7')
    t = sp.Symbol('t_1')
    point = {p: sp.Rational(i + 2, i + 7) for i, p in enumerate(params)}
    point[t] = sp.Rational(2, 7)
    recorded = {
        0: (0,94,95,52,62,74,91,36,61),
        3: (95,27,80,0,83,40,89,20,95),
        4: (56,25,31,54,0,75,19,50,47),
        5: (34,10,81,29,63,0,93,52,52),
        7: (26,3,80,57,61,83,93,0,95),
        8: (98,30,10,7,47,36,75,1,0),
    }
    witness_maps = [dict(zip(u, (p.subs(point) for p in phi[j]))) for j in range(9)]
    for own, expected in recorded.items():
        relation = reduced_generators(own)[-1]
        observed = []
        for rival in witness_maps:
            compressed = [p.subs(rival) for p in forms(own)]
            value = relation.xreplace(dict(zip(COORDINATES, compressed)))
            p, q = value.as_numer_denom()
            observed.append(int(p) * pow(int(q), -1, 101) % 101)
        assert tuple(observed) == expected
        assert [j for j, n in enumerate(observed) if n == 0] == [own]
    print("PASS: six full-generator substitutions, three exact taxon reflections, "
          "48 directed hypersurface witnesses on positive parameters")


if __name__ == "__main__":
    main()
