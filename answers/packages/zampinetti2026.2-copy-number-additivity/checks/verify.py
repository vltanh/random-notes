"""Synthetic finite breakpoint and calibrated SCONCE2 certificates."""

from fractions import Fraction
from itertools import product
import argparse


def profile(*raised):
    xs = [2] * 1000
    for i in raised:
        xs[i] += 1
    return xs


def breakpoint_count(x, y, first_bin):
    return int(first_bin and x[0] != y[0]) + sum(
        x[i + 1] - x[i] != y[i + 1] - y[i] for i in range(len(x) - 1)
    )


def finite_fixture():
    root = profile()
    u = profile(10)
    a, b, c, d = map(profile, [20, 30, 40, 50])
    for first_bin in (False, True):
        assert [breakpoint_count(tip, root, first_bin) for tip in (a, b, c, d)] == [2] * 4
        assert [breakpoint_count(tip, u, first_bin) for tip in (a, b)] == [4] * 2
        assert [
            breakpoint_count(root, u, first_bin),
            breakpoint_count(u, profile(10, 20), first_bin),
            breakpoint_count(root, profile(10, 20), first_bin),
        ] == [2, 2, 4]
        x = Fraction(9 * 2, 8 * 1000)
        epsilon = Fraction(int(first_bin), 10**10)
        assert 0 < 1 - 2 * x + epsilon < (1 - x + epsilon)**2
    print("finite fixture: checked both conventions and strict triangle obstruction")


def native_fixture():
    import dendropy
    import numpy as np
    from sparsernj.distance_provider import get_pairwise_from_lca
    from sparsernj.utils.tree_simulation import compute_triplet_distance_matrix
    from sparsernj.utils.algorithms.neighbor_joining import split_tdm

    tree = dendropy.Tree.get(data="((0,1),(2,3));", schema="newick", rooting="force-rooted")
    labels = [profile(), profile(10), profile(20), profile(30),
              profile(), profile(40), profile(50)]
    tensor = compute_triplet_distance_matrix(tree, np.array(labels, dtype=np.int32), 4)
    dist, _ = get_pairwise_from_lca(*split_tdm(tensor))
    sums = (dist[0, 1] + dist[2, 3], dist[0, 2] + dist[1, 3], dist[0, 3] + dist[1, 2])
    assert sums[0] > sums[1] == sums[2]
    print("native source quartet sums:", sums)


def sconce_fixture():
    # K=4, alpha=gamma=0, beta=1, so each bin has generator J-5I.
    # A time is represented exactly by e^(-5t), with all times positive.
    states = list(product(range(5), repeat=2))
    start = (2, 2)

    def p(x, s, t):
        return (
            (x * int(s[0] == t[0]) + (1 - x) / 5) *
            (x * int(s[1] == t[1]) + (1 - x) / 5)
        )

    def f(s):
        return Fraction(int(s[0] == 2)) - Fraction(1, 5)

    shared, left, right = Fraction(3, 5), Fraction(2, 3), Fraction(4, 7)
    J = {
        (s, t): sum(p(shared, start, a) * p(left, a, (s[0], t[0])) *
                    p(right, a, (s[1], t[1])) for a in states)
        for s in states for t in states
    }
    rows = {s: sum(J[s, t] for t in states) for s in states}
    M = {(s, t): J[s, t] / rows[s] for s in states for t in states}
    assert sum(rows.values()) == 1
    assert all(J[s, t] == J[t, s] > 0 for s in states for t in states)
    assert all(sum(rows[s] * M[s, t] for s in states) == rows[t] for t in states)
    left_mean = sum(J[s, t] * f((s[0], t[0])) for s in states for t in states)
    right_mean = sum(J[s, t] * f((s[1], t[1])) for s in states for t in states)
    joint_mean = sum(J[s, t] * f((s[0], t[0])) * f((s[1], t[1])) for s in states for t in states)
    assert left_mean / f(start) == shared * left
    assert right_mean / f(start) == shared * right
    corrected = joint_mean / (shared**2 * left * right)
    assert corrected == (Fraction(4, 25) + Fraction(12, 25) * shared) / shared**2
    # The unique positive root of this moment equation recovers shared exactly.
    assert corrected * shared**2 - Fraction(12, 25) * shared == Fraction(4, 25)
    # With common root-tip times the normalized moments distinguish these
    # candidates, whose three times do not share a single scale factor.
    candidates = [Fraction(3, 5), Fraction(2, 3), Fraction(4, 5), Fraction(1)]
    moments = [(Fraction(4, 25) + Fraction(12, 25) * x) / x**2 for x in candidates]
    assert all(x > y for x, y in zip(moments, moments[1:]))
    print("SCONCE2 fixture: checked 625 exact joint entries and recovered all time factors")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", action="store_true", help="requires the pinned upstream checkout")
    args = parser.parse_args()
    finite_fixture()
    sconce_fixture()
    if args.native:
        native_fixture()
