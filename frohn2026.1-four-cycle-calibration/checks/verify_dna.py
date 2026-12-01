#!/usr/bin/env python3
"""Independent exact checks of the local K3 character and JC pair identities.

This checks finite rational instances; it does not compile Lean or formalize
the graph-level pushforward or Hoeffding's inequality.
"""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path


STATES = tuple(product(range(2), repeat=2))


def project(j, x):
    return (x[0], x[1], x[0] ^ x[1])[j]


def k3(w, x, y):
    return w[2 * (x[0] ^ y[0]) + (x[1] ^ y[1])]


def fidelity(w, j):
    return (
        w[0] + w[1] - w[2] - w[3],
        w[0] + w[2] - w[1] - w[3],
        w[0] + w[3] - w[1] - w[2],
    )[j]


def cfn(r, x, y):
    return (1 + r) / 2 if x == y else (1 - r) / 2


def jc(r, x, y):
    return (1 + 3 * r) / 4 if x == y else (1 - r) / 4


def main():
    counts = dict(k3_channels=0, character_lumping=0, uniform_pushforward=0,
                  jc_kernels=0, jc_fidelities=0, jc_compositions=0,
                  jc_mixtures=0, jc_mismatches=0)
    for a in range(9):
        for b in range(9 - a):
            for c in range(9 - a - b):
                w = tuple(Q(v, 8) for v in (a, b, c, 8 - a - b - c))
                counts['k3_channels'] += 1
                for j, x, bit in product(range(3), STATES, range(2)):
                    lhs = sum(k3(w, x, y) for y in STATES if project(j, y) == bit)
                    assert lhs == cfn(fidelity(w, j), project(j, x), bit)
                    counts['character_lumping'] += 1
    for j, bit in product(range(3), range(2)):
        assert sum(Q(1, 4) for x in STATES if project(j, x) == bit) == Q(1, 2)
        counts['uniform_pushforward'] += 1

    rhos = (Q(-1, 3), Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1))
    gammas = (Q(1, 10), Q(1, 2), Q(9, 10))
    for r in rhos:
        w = ((1 + 3 * r) / 4,) + ((1 - r) / 4,) * 3
        for x, y in product(STATES, repeat=2):
            assert k3(w, x, y) == jc(r, x, y)
            counts['jc_kernels'] += 1
        for j in range(3):
            assert fidelity(w, j) == r
            counts['jc_fidelities'] += 1
        mismatch = sum(Q(1, 4) * jc(r, x, y)
                       for x, y in product(STATES, repeat=2) if x != y)
        assert mismatch == 3 * (1 - r) / 4
        assert 1 - Q(4, 3) * mismatch == r
        counts['jc_mismatches'] += 1
    for r, s, x, y in product(rhos, rhos, STATES, STATES):
        assert sum(jc(r, x, z) * jc(s, z, y) for z in STATES) == jc(r * s, x, y)
        counts['jc_compositions'] += 1
        for g in gammas:
            assert g * jc(r, x, y) + (1 - g) * jc(s, x, y) == jc(g * r + (1 - g) * s, x, y)
            counts['jc_mixtures'] += 1
    report = dict(status='passed', arithmetic='exact rational', **counts,
                  lean_compilation='not run', graph_pushforward='not formalized')
    (Path(__file__).with_name('dna_results.json')).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
