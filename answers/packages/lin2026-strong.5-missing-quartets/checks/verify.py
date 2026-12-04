#!/usr/bin/env python3
"""Check exact sample scores, duplicate handling, and the sparse lower-bound gadget."""

from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def splits(quad):
    a, b, c, d = quad
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))


def mask(items):
    return sum(1 << item for item in items)


def optimum(n, reports):
    """Exact subset recurrence from the paper."""
    universe = (1 << n) - 1
    encoded = [tuple(mask(pair) for pair in split) for split in reports.values()]

    @lru_cache(maxsize=None)
    def solve(clade):
        if clade.bit_count() <= 1:
            return 0
        exterior = universe ^ clade
        best = 0
        first = clade & -clade
        a = (clade - 1) & clade
        while a:
            b = clade ^ a
            if a & first:
                charged = 0
                for p, q in encoded:
                    for inside, other in ((p, q), (q, p)):
                        if inside & a == inside and other & b == other:
                            charged += 1
                            break
                        if (other & exterior).bit_count() != 1:
                            continue
                        if (inside & a == inside and (other & b).bit_count() == 1
                                or inside & b == inside and (other & a).bit_count() == 1):
                            charged += 1
                            break
                best = max(best, solve(a) + solve(b) + charged)
            a = (a - 1) & clade
        return best

    return solve(universe)


def unrooted_trees(n):
    """Enumerate trees independently by inserting a leaf on each edge."""
    trees = [((0, n), (1, n), (2, n))]
    for leaf in range(3, n):
        node = n + leaf - 2
        expanded = []
        for edges in trees:
            for index, (u, v) in enumerate(edges):
                expanded.append(edges[:index] + edges[index + 1:]
                                + ((u, node), (v, node), (leaf, node)))
        trees = expanded
    return trees


def distance_table(n, edges):
    neighbors = [[] for _ in range(2 * n - 2)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    rows = []
    for start in range(n):
        step = {start: 0}
        queue = deque([start])
        while queue:
            current = queue.popleft()
            for neighbor in neighbors[current]:
                if neighbor not in step:
                    step[neighbor] = step[current] + 1
                    queue.append(neighbor)
        rows.append(tuple(step[i] for i in range(n)))
    return rows


def split_code(rows, quad):
    candidates = splits(quad)
    return min(range(3), key=lambda k: sum(rows[a][b] for a, b in candidates[k]))


@lru_cache(maxsize=None)
def signatures(n):
    quads = tuple(combinations(range(n), 4))
    tables = (distance_table(n, edges) for edges in unrooted_trees(n))
    return [tuple(split_code(rows, q) for q in quads) for rows in tables]


def from_codes(n, codes):
    return {q: splits(q)[k] for q, k in zip(combinations(range(n), 4), codes) if k >= 0}


def arbitrary_sample(reports, draw):
    sampled = {}
    for positions in combinations(range(len(draw)), 4):
        original = tuple(sorted(draw[i] for i in positions))
        if len(set(original)) < 4 or original not in reports:
            continue
        lifts = {draw[i]: i for i in positions}
        sampled[positions] = tuple(tuple(lifts[x] for x in p) for p in reports[original])
    return sampled


def observed_sample(reports, draw):
    distinct = sorted(set(draw))
    position = {x: i for i, x in enumerate(distinct)}
    return {tuple(position[i] for i in q): tuple(tuple(position[i] for i in p) for p in split)
            for q, split in reports.items() if set(q) <= position.keys()}


def verify_optima():
    rng = Random(685317)
    tested = 0
    for n in (5, 6, 7, 8):
        count = comb(n, 4)
        if n == 5:
            cases = product(range(-1, 3), repeat=count)
        else:
            cases = [tuple(rng.randrange(-1, 3) for _ in range(count)) for _ in range(12)]
        for codes in cases:
            reports = from_codes(n, codes)
            entries = tuple((i, code) for i, code in enumerate(codes) if code >= 0)
            brute = max(sum(signature[i] == code for i, code in entries)
                        for signature in signatures(n))
            assert optimum(n, reports) == brute, (n, codes)
            tested += 1
    print(f"{tested} exact sample optimizations matched independent binary-tree enumeration")


def verify_sampling():
    rng = Random(1879651)
    tested = 0
    for n in (4, 5, 6, 7):
        for _ in range(30):
            reports = from_codes(n, (rng.randrange(-1, 3) for _ in range(comb(n, 4))))
            draw = tuple(rng.randrange(n) for _ in range(8))
            sample = arbitrary_sample(reports, draw)
            restricted = observed_sample(reports, draw)
            assert (optimum(len(draw), sample) == len(sample)) == (
                optimum(len(set(draw)), restricted) == len(restricted))
            tested += 1
    reports = from_codes(5, (1, -1, 2, 0, -1))
    total = sum(len(arbitrary_sample(reports, draw)) for draw in product(range(5), repeat=5))
    exact_mean = Fraction(total, 5**5 * comb(5, 4))
    assert exact_mean == Fraction(24 * len(reports), 5**4)
    print(f"{tested} duplicate-mask comparisons and one exact density expectation passed")


def verify_sparse_gadget():
    r, a, b, c, d = range(5)
    bad = {
        (r, a, b, c): ((a, b), (c, r)),
        (r, a, c, d): ((a, c), (d, r)),
        (r, a, b, d): ((a, d), (b, r)),
    }
    good = dict(bad)
    good[(r, a, b, d)] = ((a, b), (d, r))
    assert optimum(5, bad) == 2
    assert optimum(5, good) == 3
    for size in range(1, 5):
        report_incidence = {}
        for copies in product(range(size), repeat=5):
            picks = [index * size + copy for index, copy in enumerate(copies)]
            for base in bad:
                q = tuple(picks[i] for i in base)
                report_incidence[q] = report_incidence.get(q, 0) + 1
        assert len(report_incidence) == 3 * size**4
        assert set(report_incidence.values()) == {size}
    print("Five-leaf incompatibility and four exact blowup incidence counts passed")


if __name__ == "__main__":
    verify_optima()
    verify_sampling()
    verify_sparse_gadget()
