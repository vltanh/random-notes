"""Exact positive-parameter recovery, paired reflections, and strict boundaries."""

from fractions import Fraction
from hashlib import sha256
import re
from pathlib import Path
from random import Random
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from images import REFLECTED, recover
from coordinates import SWAP, affine_coordinates, u

SOURCE = Path(__file__).resolve().parents[1] / "upstream/fiveCycleParams.m2"


def load_parameterizations():
    assert sha256(SOURCE.read_bytes()).hexdigest() == (
        "4a31cda1ed2310497f90ad4d57bc608f2daf63441de8cf157b3c403be246cb61"
    )
    x0 = sp.Symbol("x_0")
    return {
        int(j): tuple(sp.sympify(p.strip().replace("^", "**")).subs(x0, 1)
                      for p in body.split(",") if p.strip())[1:]
        for j, body in re.findall(r"im(\d+)\s*=\s*\{([^{}]+)\}", SOURCE.read_text())
    }


def affine_codimension(phi):
    params = sorted(set().union(*(p.free_symbols for p in phi)), key=str)
    polys = [sp.Poly(p, *params) for p in (sp.S.One, *phi)]
    terms = set().union(*(set(poly.monoms()) for poly in polys))
    coefficients = sp.Matrix([[p.coeff_monomial(term) for p in polys] for term in terms])
    return 16 - coefficients.rank()


def source_point(probabilities, assignment):
    return [p.subs(assignment) for p in probabilities]


def check_coordinate_basis(phi):
    for j in (0, 1, 4, 5, 6):
        affine, coordinates = affine_coordinates(j)
        assert len(affine) == affine_codimension(phi[j])
        assert sp.linear_eq_to_matrix([*affine, *coordinates], *u)[0].det()
        observed = dict(zip(u, phi[j]))
        assert all(sp.expand(p.xreplace(observed)) == 0 for p in affine)
    t = sp.Symbol("t_1")
    for other, (model, rename, flip) in REFLECTED.items():
        substitution = {sp.Symbol(k): sp.Symbol(v) for k, v in rename.items()}
        if flip:
            substitution[t] = 1-t
        for i, symbol in enumerate(u):
            source = phi[model][u.index(SWAP[symbol])].xreplace(substitution)
            assert sp.expand(source - phi[other][i]) == 0


def check_compressed_maps(phi):
    t = sp.Symbol("t_1")
    x1, x2, x3, x4, x5 = sp.symbols("x_1:6")
    b = x3
    y = (1-t)*x5
    w = t*x2
    g = b*w+y*b**3
    first = (y*(1-b**3), b, t+y*b**3, b*y*(1-b**2), b*t+y*b**3,
             w+y*b**3, g, x1**6*g)
    b = x1*x2
    y = (1-t)*x4
    r = t*x3
    n = b*r*x1**2
    sixth = (n+y, b, t-n, r-n, n+b*y, b*t-n, b*r-n, n+b*x2**2*y)
    for model, predicted in ((1, first), (6, sixth)):
        _, coords = affine_coordinates(model)
        raw = dict(zip(u, phi[model]))
        assert all(sp.expand(left.xreplace(raw)-right) == 0
                   for left, right in zip(coords, predicted))


def main():
    phi = load_parameterizations()
    check_coordinate_basis(phi)
    check_compressed_maps(phi)
    random = Random(46704)
    matched = 0
    for j in range(9):
        domain = sorted(set().union(*(p.free_symbols for p in phi[j])), key=str)
        for _ in range(12):
            truth = {symbol: sp.Rational(random.randrange(1, 17), 17) for symbol in domain}
            observed = source_point(phi[j], truth)
            result = recover(j, observed)
            assert result is not None
            assert set(result) == set(map(str, truth))
            assert all(sp.simplify(result[str(symbol)]-value) == 0
                       for symbol, value in truth.items()), (j, truth, result)
            matched += 1
            mutated = list(observed)
            mutated[0] += Fraction(1, 10000)
            assert recover(j, mutated) is None

        base = dict.fromkeys(domain, sp.Rational(1, 2))
        for value in (0, 1):
            for x in domain:
                changed = {**base, x: value}
                assert recover(j, source_point(phi[j], changed)) is None, (j, x, value)
        first_edge = next(x for x in domain if str(x).startswith("x_"))
        beyond = source_point(phi[j], {**base, first_edge: sp.Rational(101, 100)})
        assert all(p > 0 for p in beyond) and sum(beyond) == 1
        assert recover(j, beyond) is None

    cross = {symbol: sp.Rational(i+2, i+9)
             for i, symbol in enumerate(sp.symbols("t_1 x_1 x_2 x_3 x_4 x_5 x_6"))}
    for j in range(9):
        observed = source_point(phi[j], cross)
        assert [k for k in range(9) if recover(k, observed) is not None] == [j]
    print(f"PASS: {matched} exact five-parameter recoveries, {matched} affine corruptions, "
          "90 excluded boundary fixtures, 9 positive nonphysical vectors, "
          "and 81 directed membership comparisons")


if __name__ == "__main__":
    main()
