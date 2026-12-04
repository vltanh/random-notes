"""Rational membership tests and positive recoveries for nine full five-cycle maps."""

import sympy as sp

from coordinates import SWAP, affine_coordinates, u

REFLECTED = {
    2: (1, {}, True),
    3: (0, {"x_3": "x_2"}, True),
    7: (5, {}, True),
    8: (4, {"x_2": "x_1"}, False),
}


def _image_04(model, q):
    a, b, c, d, e, f, g, h, k = q
    if not 0 < b < 1:
        return None
    y = (d - a) / (b - 1)
    n = a - y
    t, r = c + n, f + n
    if not (0 < t < 1 and 0 < y < 1 - t and 0 < r < t):
        return None
    x = r / t
    if model == 0:
        z = k / (x**3 * b * (t + x**3 * b**2 * y))
        expected_n = b * t * x**3
        sixth_power = "x_1"
    else:
        z = (5*n + 2*y*x**6*b**3) / (3*t*x**3*b)
        expected_n = n
        sixth_power = "x_2"
    if not (0 < z < 1 and n == expected_n and e == b*t - n
            and g == b*r - n and h == n + b**3*y):
        return None
    if model == 4 and k != b*t*x**3 - 2*n/3 + y*b**3*x**6/3:
        return None
    return {sixth_power: z**sp.Rational(1, 6), "x_3": x,
            "x_4": b, "x_5": y/(1-t), "t_1": t}


def _image_5(q):
    a, b, c, d, e, f, g, h, k = q
    if not 0 < b < 1:
        return None
    p = (d - b*a) / (b - 1)
    y, t, v, w = a + p, c - p, f - p, k - p
    if not (0 < t < 1 and 0 < y < 1-t and 0 < v):
        return None
    x_squared = w / (b*v)
    if not (0 < x_squared < 1 and v**2 < t**2*x_squared
            and p == y*b**3*x_squared**3 and e == b*t+p
            and g == b**3*y-p and h == b*v+p):
        return None
    x = sp.sqrt(x_squared)
    return {"x_1": v/(t*x), "x_2": x, "x_4": b,
            "x_5": y/(1-t), "t_1": t}


def _image_1(q):
    a, b, c, d, e, f, g, k = q
    if not 0 < b < 1:
        return None
    y = a / (1-b**3)
    t, w = c-y*b**3, f-y*b**3
    if not (0 < t < 1 and 0 < y < 1-t and 0 < w < t
            and d == y*b*(1-b**2) and e == b*t+y*b**3
            and g == b*w+y*b**3 and 0 < k < g):
        return None
    return {"x_1": (k/g)**sp.Rational(1, 6), "x_2": w/t, "x_3": b,
            "x_5": y/(1-t), "t_1": t}


def _image_6(q):
    a, b, c, d, e, f, g, k = q
    if not 0 < b < 1:
        return None
    y = (e-a) / (b-1)
    n = a-y
    t, r = c+n, d+n
    if not (0 < t < 1 and 0 < y < 1-t and 0 < r < t):
        return None
    x_squared = n / (b*r)
    if not (b**2 < x_squared < 1 and f == b*t-n and g == b*r-n
            and k == n+b**3*y/x_squared):
        return None
    x = sp.sqrt(x_squared)
    return {"x_1": x, "x_2": b/x, "x_3": r/t,
            "x_4": y/(1-t), "t_1": t}


def recover(archive_index, probabilities):
    """Recover the five visible parameters from exact inputs, or return None."""
    if archive_index not in range(9):
        raise ValueError("expected an archive index from 0 through 8")
    p = tuple(map(sp.Rational, probabilities))
    if len(p) != 15:
        raise ValueError("expected fifteen quintet probabilities in Table 1 order")
    model, rename, swap_t = REFLECTED.get(archive_index, (archive_index, {}, False))
    if archive_index in REFLECTED:
        p = tuple(p[u.index(SWAP[symbol])] for symbol in u)
    affine, coordinates = affine_coordinates(model)
    observed = dict(zip(u, p))
    if any(poly.xreplace(observed) != 0 for poly in affine):
        return None
    q = [poly.xreplace(observed) for poly in coordinates]
    if model in (0, 4):
        result = _image_04(model, q)
    else:
        result = {1: _image_1, 5: _image_5, 6: _image_6}[model](q)
    if result is None:
        return None
    if swap_t:
        result["t_1"] = 1 - result["t_1"]
    return {rename.get(name, name): value for name, value in result.items()}
