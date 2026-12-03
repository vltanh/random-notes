#!/usr/bin/env python3
"""Exact finite checks for the CAMUS budget and quartet mixture."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import json
from pathlib import Path
import re

ROOT = 14
DONOR_SPLIT = 15
CATERPILLAR = (
    8, 8, 9, 10, 11, 12, 13, 14,
    9, 10, 11, 12, 13, 14, None, None,
)
TWO_GRAFTS = (
    8, 8, 9, 9, 10, 10, 11, 11,
    12, 12, 13, 13, 14, 14, None, None,
)
PLATEAU_QUARTETS = ((0, 3, 1, 2), (1, 7, 2, 5), (1, 7, 5, 6), (2, 4, 3, 5))


def upward(parent, node):
    result = set()
    while node is not None:
        assert node not in result
        result.add(node)
        node = parent[node]
    return result


def induced_split(parent, quartet):
    a, b, c, d = [upward(parent, x) for x in quartet]
    return len(a ^ b) + len(c ^ d) < min(
        len(a ^ c) + len(b ^ d), len(a ^ d) + len(b ^ c)
    )


def possible_additions(parent, quartets):
    base = [induced_split(parent, q) for q in quartets]
    paths = {i: upward(parent, i) for i in range(ROOT + 1)}
    for donor, recipient in product(range(ROOT), repeat=2):
        if recipient in paths[donor]:
            continue
        switched = list(parent)
        switched[donor] = switched[recipient] = DONOR_SPLIT
        switched[DONOR_SPLIT] = parent[donor]
        gains = frozenset(
            i for i, q in enumerate(quartets, start=1)
            if not base[i - 1] and induced_split(switched, q)
        )
        if gains:
            a, b = paths[parent[donor]], paths[parent[recipient]]
            # In both input trees below every ancestral vertex has a
            # greater index, so the least common ancestor is the minimum.
            cycle = (a ^ b) | {min(a & b)}
            yield (donor, recipient), gains, cycle


def check_plateau():
    addons = list(possible_additions(CATERPILLAR, PLATEAU_QUARTETS))
    assert Counter(tuple(sorted(g)) for _, g, _ in addons) == {
        (1,): 13, (2,): 6, (3,): 14, (4,): 14, (2, 3): 7,
    }
    double = [c for _, g, c in addons if len(g) == 2]
    assert all(set(range(9, 15)) <= c for c in double)
    assert all(len(c) >= 2 for _, _, c in addons)
    best = []
    for k in range(4):
        scores = (
            len(set().union(*(e[1] for e in edges)))
            for edges in combinations(addons, k)
            if all(x[2].isdisjoint(y[2]) for x, y in combinations(edges, 2))
        )
        best.append(max(best[-1:] + list(scores)))
    assert best == [0, 2, 2, 3]
    proposed = [(1, 2), (4, 9), (6, 5)]
    chosen = [e for e in addons if e[0] in proposed]
    assert len(chosen) == 3
    assert all(x[2].isdisjoint(y[2]) for x, y in combinations(chosen, 2))
    assert set().union(*(e[1] for e in chosen)) == {1, 3, 4}
    print("54 productive rooted additions checked; budget scores 0, 2, 2, 3")


def check_local_witnesses():
    w = ((0, 2, 1, 3), (4, 6, 5, 7))
    addons = list(possible_additions(TWO_GRAFTS, w))
    support1 = {e for e, g, _ in addons if 1 in g}
    support2 = {e for e, g, _ in addons if 2 in g}
    assert support1 and support2 and support1.isdisjoint(support2)
    moves = [e for e in addons if e[0] in ((0, 2), (4, 6))]
    assert moves[0][2].isdisjoint(moves[1][2])
    print(f"Disjoint local supports of sizes {len(support1)} and {len(support2)} checked")


def excess(mass, q):
    return mass[q] - min(mass)


def check_mixture_and_screen():
    grid = (F(1, 11), F(2, 7), F(1, 2), F(4, 5), F(8, 9))
    checks = 0
    for w, s1, s2, q1, q2 in product(grid, grid, grid, range(3), range(3)):
        common = (w*s1 + (1-w)*s2) / 3
        extra = tuple(
            (w*(1-s1) if q == q1 else 0) + ((1-w)*(1-s2) if q == q2 else 0)
            for q in range(3)
        )
        true = tuple(common + w for w in extra)
        assert sum(true) == 1
        assert tuple(excess(true, q) for q in range(3)) == extra
        for a, b in product(range(3), repeat=2):
            shifted = list(true)
            delta = shifted[a] / 10
            shifted[a] -= delta
            shifted[b] += delta
            noise = max(
                abs((true[q]-true[r])-(shifted[q]-shifted[r]))
                for q, r in product(range(3), repeat=2)
            )
            assert noise <= 2*delta
            for q in range(3):
                assert abs(excess(shifted, q)-extra[q]) <= noise
            checks += 1
    print(f"{checks} exact mixture and gap perturbation cases checked")


def check_nonidentifiability():
    grid = (F(1, 11), F(2, 7), F(1, 2), F(4, 5))
    for w, s, t, joined, separate in product(grid, repeat=5):
        survival = (1-w)*s + w*s*t
        mix = (1-w)*((1-s)*joined+s*separate) + w*((1-s*t)*joined+s*t*separate)
        assert 0 < survival < 1 and mix == (1-survival)*joined+survival*separate
    base = (F(1, 2), F(1, 3), F(1, 6))
    alternate = (F(0), F(1, 3), F(2, 3))
    for w, loci in product(grid, range(1, 6)):
        p = tuple((1-w)*a + w*b for a, b in zip(base, alternate))
        tv = sum(
            abs(prod(p[x] for x in row) - prod(base[x] for x in row))
            for row in product(range(3), repeat=loci)
        ) / 2
        assert tv <= 1-(1-w)**loci
    print("1024 exact effective-stem identities and 20 finite-sample TV cases checked")


def check_statements():
    lean = Path(__file__).resolve().parents[1] / "lean"
    name = "CamusQuartetStop"
    registry = lean / "palomar" / name
    sources = [lean / name / "Main.lean", registry / "Challenge.lean", registry / "Solution.lean"]
    declarations = [dict(re.findall(r"^theorem (\w+)([\s\S]*?)(?= :=)", f.read_text(), re.M)) for f in sources]
    assert declarations[0] == declarations[1] == declarations[2]
    expected = json.loads((registry / "comparator.json").read_text())["theorem_names"]
    assert set(declarations[0]) == {s.split(".")[-1] for s in expected}
    assert len(re.findall(r"^  sorry$", sources[0].read_text(), re.M)) == len(expected)
    print(f"{len(expected)} matching draft Lean theorem statements checked")


if __name__ == "__main__":
    check_plateau()
    check_local_witnesses()
    check_mixture_and_screen()
    check_nonidentifiability()
    check_statements()
