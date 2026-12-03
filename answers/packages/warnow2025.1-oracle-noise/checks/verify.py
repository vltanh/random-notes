"""Exact checks for the oracle-noise quartet and a finite filtering example."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, exp

NUCLEOTIDES = tuple(range(4))
PATTERNS = tuple(product(NUCLEOTIDES, repeat=4))
QUARTETS = ((0, 0, 1, 1), (0, 1, 0, 1))


def kernel(refresh, source, destination):
    if source == destination:
        return 1 - 3 * refresh / 4
    return refresh / 4


def masses(topology, tau, fidelity):
    raw = defaultdict(F)
    genuine = defaultdict(F)
    pendant = 1 - fidelity
    for root, left, right in product(NUCLEOTIDES, repeat=3):
        base = F(1, 4) * kernel(tau, root, left) * kernel(tau, root, right)
        parents = tuple((left, right)[side] for side in topology)
        internal_changes = (root != left) + (root != right)
        for site in PATTERNS:
            mass = base
            n_changes = internal_changes
            for parent, nucleotide in zip(parents, site):
                mass *= kernel(pendant, parent, nucleotide)
                n_changes += parent != nucleotide
            raw[site] += mass
            if n_changes == 1:
                genuine[site] += mass
    assert sum(raw.values()) == 1
    return raw, genuine


def vertex_pattern(topology, site):
    return all((site[i] == site[j]) == (topology[i] == topology[j])
               for i in range(4) for j in range(4))


def singleton_pattern(site):
    counts = sorted([site.count(x) for x in set(site)])
    return counts == [1, 3]


def paired_laws(tau, fidelity, cap):
    first, second = (masses(topology, tau, fidelity) for topology in QUARTETS)
    law0 = {}
    law1 = {}
    exact_cap = F(0)
    for site in PATTERNS:
        raw0, genuine0 = first[0][site], first[1][site]
        raw1, genuine1 = second[0][site], second[1][site]
        t0 = genuine0 / raw0
        t1 = genuine1 / raw1
        h = max(t0, t1)
        assert h < 1
        oracle0 = (h - t0) / (1 - t0)
        oracle1 = (h - t1) / (1 - t1)
        assert 0 <= oracle0 <= cap
        assert 0 <= oracle1 <= cap
        exact_cap = max(exact_cap, oracle0, oracle1)
        law0[site, True] = genuine0 + oracle0 * (raw0 - genuine0)
        law0[site, False] = raw0 - law0[site, True]
        law1[site, True] = genuine1 + oracle1 * (raw1 - genuine1)
        law1[site, False] = raw1 - law1[site, True]
    return first, second, law0, law1, exact_cap


def check_reset():
    for tau in (F(1, 2), F(1, 20)):
        diagonal = 1 - 3 * tau / 4
        q = tau * diagonal / 8
        a = 12 * F(1, 4) ** 4 * q
        first, second, law0, law1, minimum = paired_laws(tau, F(0), q)
        assert law0 == law1
        assert minimum == q
        for topology, (raw, genuine), law in zip(QUARTETS, (first, second), (law0, law1)):
            for site in PATTERNS:
                assert raw[site] == F(1, 4) ** 4
                expected = (
                    diagonal ** 2 / 4 if singleton_pattern(site)
                    else q if vertex_pattern(topology, site) else 0
                )
                assert genuine[site] / raw[site] == expected
            assert sum(genuine[s] for s in PATTERNS if vertex_pattern(topology, s)) == a
            assert sum(law[s, True] - genuine[s] for s in PATTERNS) == a
        print(f"reset tau={tau}: common law, optimal cap {q}, a=b={a}")


def check_finite_branch():
    tau = F(1, 20)
    fidelity = F(1, 100)
    first, second, law0, law1, minimum = paired_laws(tau, fidelity, F(1, 50))
    joint_tv = sum(abs(law0[z] - law1[z]) for z in law0) / 2
    raw_tv = sum(abs(first[0][x] - second[0][x]) for x in PATTERNS) / 2
    assert joint_tv == raw_tv
    assert 0 < joint_tv <= 6 * fidelity ** 2
    print(f"finite pendants: cap {minimum}, joint TV {joint_tv} <= {6 * fidelity**2}")


def check_filter():
    # Two genuine splits and one outside split, plus rejected sites.
    k = 50
    a, b = F(2, 5), F(1, 40)
    threshold = (a + b) / 2
    reject = 1 - 2 * a - b
    failure = F(0)
    for first in range(k + 1):
        for second in range(k - first + 1):
            for false in range(k - first - second + 1):
                other = k - first - second - false
                probability = (
                    comb(k, first) * comb(k - first, second) * comb(k - first - second, false)
                    * a ** (first + second) * b ** false * reject ** other
                )
                if min(first, second) < k * threshold or false >= k * threshold:
                    failure += probability
    assert failure <= 3 * exp(-k * (a - b) ** 2 / 2)
    print(f"filter example: exact-risk computation {float(failure):.8f}")


if __name__ == "__main__":
    check_reset()
    check_finite_branch()
    check_filter()
