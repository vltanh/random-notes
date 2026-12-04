"""Exact rational certificates for BROOQS's population spectral orders."""
from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import combinations, product
from math import comb, prod
import json
from pathlib import Path


def matrix(gamma, survival):
    """Sum one-lineage MSC quartet laws over the two parental trees."""
    n = len(survival) + 2
    rows = [[Q(0) for _ in range(n)] for _ in range(n)]
    for weight, order in ((gamma, list(range(n))),
                          (1 - gamma, list(range(1, n)) + [0])):
        for a, b, c, d in combinations(order, 4):
            minor = prod(survival[b - 1:c - 1]) / 3
            major = 1 - 2 * minor
            for i, j in combinations((a, b, c, d), 2):
                rows[i][j] += weight * (major if (i, j) in ((a, b), (c, d)) else minor)
                rows[j][i] = rows[i][j]
    assert all(sum(row) == comb(n - 1, 3) for row in rows)
    return rows


def inertia_above(square, threshold):
    """Positive pivots in LDL^T, which count eigenvalues above threshold."""
    n = len(square)
    work = [[square[i][j] - (threshold if i == j else 0)
             for j in range(n)] for i in range(n)]
    positive = 0
    for k in range(n):
        pivot = work[k][k]
        assert pivot != 0
        positive += pivot > 0
        for i in range(k + 1, n):
            for j in range(i, n):
                work[j][i] -= work[i][k] * work[j][k] / pivot
    return positive


def wedge(p, q):
    return p[0] * q[1] - p[1] * q[0]


def cyclic_order(points):
    def half(p):
        return int(p[1] < 0 or (p[1] == 0 and p[0] < 0))

    def compare(i, j):
        p, q = points[i], points[j]
        if half(p) != half(q):
            return half(p) - half(q)
        cross = wedge(p, q)
        assert cross != 0
        return -1 if cross > 0 else 1

    result = sorted(range(len(points)), key=cmp_to_key(compare))
    start = result.index(0)
    result = result[start:] + result[:start]
    return result


def check_certificate(item):
    gamma = Q(item["gamma"])
    survivals = [Q(x) for x in item["survivals"]]
    assert 0 < gamma < 1 and all(0 < x < 1 for x in survivals)
    F = matrix(gamma, survivals)
    n = len(F)
    rho = comb(n - 1, 3)
    epsilon = Q(item["error"])
    radius = Q(item["radius"])
    centers = [Q(x) for x in item["eigenvalues"]]
    intervals = [(center - radius, center + radius) for center in centers]
    assert len(intervals) == 3
    for k, (low, high) in enumerate(intervals):
        assert inertia_above(F, low) == k + 2
        assert inertia_above(F, high) == k + 1
        assert high < (rho if k == 0 else intervals[k - 1][0])

    vectors = [[Q(entry) for entry in col] for col in item["vectors"]]
    assert len(vectors) == 2
    for k, (vector, center) in enumerate(zip(vectors, centers)):
        assert len(vector) == n
        separation = min((rho if k == 0 else intervals[k - 1][0]) - center,
                         center - intervals[k + 1][1])
        assert separation > 0
        norm_error = abs(sum(x * x for x in vector) - 1)
        residual = [sum(a * b for a, b in zip(row, vector)) - center * x
                    for row, x in zip(F, vector)]
        # Orthogonal projection onto the other eigenvectors has norm at most
        # residual norm / separation. Normalize the component on this axis.
        allowed = epsilon - norm_error
        assert allowed > 0
        assert 4 * sum(x * x for x in residual) < (allowed * separation) ** 2

    points = list(zip(*vectors))
    assert all(x * x + y * y < 4 for x, y in points)
    order = cyclic_order(points)
    assert order == item["oriented_order"]
    for i, j in zip(order, order[1:] + order[:1]):
        assert wedge(points[i], points[j]) > 8 * epsilon
    undirected = min(order, order[:1] + order[:0:-1])
    assert undirected == item["reported_order"]

    # The sign of this boundary wedge distinguishes the 19/20 examples.
    sign_lo, sign_hi = map(Q, item["last_true_wedge"])
    last = wedge(points[-2], points[-1])
    if order[1] > order[-1]:
        last = -last
    assert sign_lo < last - 6 * epsilon < last + 6 * epsilon < sign_hi
    return undirected


def check_small_formulas():
    totals = [0, 0]
    for length in (2, 3):
        for g, a, b in product([Q(1, 5), Q(1, 2), Q(4, 5)], repeat=3):
            if length == 2:
                F = matrix(g, [1 - a, 1 - b])
                assert F[0][1] - F[0][2] == g * a
                assert F[0][3] - F[0][2] == (1 - g) * b
                for j in range(1, 4):
                    k, l = sorted(set(range(1, 4)) - {j})
                    assert F[0][j] == F[k][l]
                totals[0] += 1
            elif g == Q(1, 2):
                F = matrix(g, [1 - a, 1 - b, 1 - a])
                R = [[6 * (F[i][j] - (i != j)) for j in range(5)] for i in range(5)]
                u, v = a * (4 - b), b * (4 - a)
                expected = [[0, u, -u, -u, u], [u, 0, 2*v, -v, -u-v],
                            [-u, 2*v, 0, 4*a-4*b, -v],
                            [-u, -v, 4*a-4*b, 0, 2*v], [u, -u-v, -v, 2*v, 0]]
                assert R == expected
                totals[1] += 1
    return totals


if __name__ == "__main__":
    print("Exact small-case checks", check_small_formulas())
    for item in json.loads(Path(__file__).with_name("certificates.json").read_text()):
        result = check_certificate(item)
        print(item["name"], result, "last true edge wedge", item["last_true_wedge"])
