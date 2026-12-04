"""Full affine generators for the six cases missing from Cummings et al. Table 4."""

from pathlib import Path
import re

import sympy as sp

u = sp.symbols("u_1:16")
a, b, c, d, e, f, g, h, k = COORDINATES = sp.symbols("a b c d e f g h k")
s = b - 1
Y = d - a
N = b * a - d
T = N + s * c
R = N + s * f

CORE_FORMS = {
    0: (
        "3*u_10-3*u_11-3*u_15+9*u_6+6*u_8+3*u_9",
        "3*u_10+3*u_15+3*u_3+3*u_6+3*u_8",
        "u_1+2*u_13+4*u_15+2*u_3-6*u_6-u_8-2*u_9",
        "3*u_10-3*u_11-3*u_15+12*u_6+6*u_8",
        "6*u_15+3*u_3-9*u_6",
        "3*u_13+3*u_15-3*u_6-3*u_9",
        "6*u_15-6*u_6",
        "3*u_10-3*u_11-3*u_15+18*u_6",
        "-15*u_10+15*u_11+15*u_15",
    ),
    4: (
        "9*u_10-9*u_11-9*u_15+9*u_6+6*u_8+3*u_9",
        "3*u_10+3*u_15+3*u_3+3*u_6+3*u_8",
        "u_1-6*u_10+6*u_11+2*u_13+10*u_15+2*u_3-6*u_6-u_8-2*u_9",
        "9*u_10-9*u_11-9*u_15+12*u_6+6*u_8",
        "-6*u_10+6*u_11+12*u_15+3*u_3-9*u_6",
        "-6*u_10+6*u_11+3*u_13+9*u_15-3*u_6-3*u_9",
        "-6*u_10+6*u_11+12*u_15-6*u_6",
        "9*u_10-9*u_11-9*u_15+18*u_6",
        "-9*u_10+9*u_11+9*u_15",
    ),
    5: (
        "18*u_10-18*u_11-18*u_15+9*u_6+6*u_8+3*u_9",
        "3*u_10+3*u_15+3*u_3+3*u_6+3*u_8",
        "u_1-15*u_10+15*u_11+2*u_13+19*u_15+2*u_3-6*u_6-u_8-2*u_9",
        "18*u_10-18*u_11-18*u_15+12*u_6+6*u_8",
        "-15*u_10+15*u_11+21*u_15+3*u_3-9*u_6",
        "-15*u_10+15*u_11+3*u_13+18*u_15-3*u_6-3*u_9",
        "18*u_10-18*u_11-18*u_15+18*u_6",
        "-15*u_10+15*u_11+21*u_15-6*u_6",
        "-15*u_10+15*u_11+15*u_15",
    ),
}

# Each unrooted binary quintet is determined by its two cherries.
CHERRIES = ("AB DE", "AB CE", "AB CD", "AC DE", "AC BE", "AC BD",
            "AD CE", "AD BE", "AD BC", "AE CD", "AE BD", "AE BC",
            "BC DE", "BD CE", "BE CD")
REFLECTION = str.maketrans("ABCDE", "AEDCB")


def reflected_index(name):
    reflected = ["".join(sorted(cherry.translate(REFLECTION))) for cherry in name.split()]
    return CHERRIES.index(" ".join(sorted(reflected)))


SWAP = {symbol: u[reflected_index(cherries)] for symbol, cherries in zip(u, CHERRIES)}
REVERSE = {3: 0, 8: 4, 7: 5}


def forms(archived_index):
    core = REVERSE.get(archived_index, archived_index)
    result = [sp.sympify(expr) for expr in CORE_FORMS[core]]
    if core != archived_index:
        return [p.xreplace(SWAP) for p in result]
    return result


def divide_by_s(polynomial):
    return sp.Poly(polynomial, b).exquo(sp.Poly(s, b)).as_expr().expand()


def graph_and_numerator(archived_index):
    """Three graph equations and the factored hypersurface times b−1."""
    core = REVERSE.get(archived_index, archived_index)
    if core in (0, 4):
        graph = (e - b * (a + c) + d,
                 g - b * (f + a) + d,
                 h - a - (b**2 + b + 1) * (d - a))
        if core == 0:
            numerator = b * R**3 - N * T**2
        else:
            numerator = (3 * k * s + 2 * N) * T**6 - 3 * b * R**3 * T**4 - Y * b**3 * R**6
    elif core == 5:
        P = d - b * a
        graph = (e + d - b * (a + c),
                 g - (b**2 + b + 1) * d + (b**2 + b) * a,
                 h - b * (f + a) + d)
        numerator = (a*s + P) * (k*s - P)**3 - P * (f*s - P)**3
    else:
        raise ValueError("expected im0, im3, im4, im5, im7, or im8")
    return graph, numerator


def reduced_generators(archived_index):
    graph, numerator = graph_and_numerator(archived_index)
    return (*graph, divide_by_s(numerator))


def load_parameterizations(path):
    """Parse the pinned, data-only Macaulay2 map definitions."""
    raw = Path(path).read_text()
    x0 = sp.Symbol("x_0")
    return {
        int(index): tuple(sp.sympify(expr.strip().replace("^", "**")).subs(x0, 1)
                          for expr in body.split(",") if expr.strip())[1:]
        for index, body in re.findall(r"im(\d+)\s*=\s*\{([^{}]+)\}", raw)
    }


def affine_relations(parameterization):
    """Linear kernel from the exact rational coefficient matrix of (1, phi_i)."""
    domain = sorted(set().union(*(expr.free_symbols for expr in parameterization)), key=str)
    columns = [sp.Poly(expr, *domain) for expr in (sp.S.One, *parameterization)]
    powers = sorted(set().union(*(set(col.monoms()) for col in columns)))
    matrix = sp.Matrix([[col.coeff_monomial(power) for col in columns] for power in powers])
    return [
        vector[0] + sum(coef * coord for coef, coord in zip(vector[1:], u))
        for vector in matrix.nullspace()
    ]


def known_affine_relations(archived_index):
    template = (
        "-u_2+u_3",
        "-u_5+u_6",
        "-u_10+u_11+u_7-u_8",
        "u_1+2*u_10+u_12+3*u_13+2*u_2-u_4+4*u_5+2*u_7+2*u_8-u_9-1",
        "u_1+2*u_10+u_12+3*u_14+2*u_2+2*u_4+u_5-u_7+2*u_8+2*u_9-1",
        "-u_14+u_15",
    )
    affine = [sp.sympify(expr) for expr in template]
    if archived_index in REVERSE:
        return [expr.xreplace(SWAP) for expr in affine]
    return affine


def full_generators(archived_index):
    replacements = dict(zip(COORDINATES, forms(archived_index)))
    return (*known_affine_relations(archived_index),
            *(polynomial.xreplace(replacements) for polynomial in reduced_generators(archived_index)))
