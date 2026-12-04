"""Independent edge-insertion enumeration and exact rational beam checks."""

from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from beam import (State, beam_search, contract, merge_bounds, profile_order,
                  row_bound, separation_order, two_cherry_bound)


def edge(a, b):
    return min(a, b), max(a, b)


@lru_cache(maxsize=None)
def trees(m):
    """Generate each unrooted binary topology exactly once."""
    if m == 3:
        return (((-1, 0), (-1, 1), (-1, 2)),)
    result = []
    new_internal = 2 - m
    for tree in trees(m - 1):
        for a, b in tree:
            result.append(tuple(e for e in tree if e != (a, b)) +
                          (edge(a, new_internal), edge(b, new_internal),
                           edge(m - 1, new_internal)))
    return tuple(result)


@lru_cache(maxsize=None)
def path_lengths(tree, m):
    neighbors = {}
    for a, b in tree:
        neighbors.setdefault(a, []).append(b)
        neighbors.setdefault(b, []).append(a)
    out = []
    for start in range(m):
        visited = {start: 0}
        work = deque([start])
        while work:
            a = work.popleft()
            for b in neighbors[a]:
                if b not in visited:
                    visited[b] = visited[a] + 1
                    work.append(b)
        out.append(tuple(visited[j] for j in range(m)))
    return tuple(out)


def tree_score(tree, d):
    tau = path_lengths(tree, len(d))
    return sum(d[i][j] / 2 ** (tau[i][j] - 1)
               for i, j in combinations(range(len(d)), 2))


def tree_edges(forest):
    edges = []
    internal = 0

    def visit(node):
        nonlocal internal
        if isinstance(node, int):
            return node
        internal -= 1
        parent = internal
        for child in node:
            edges.append(edge(parent, visit(child)))
        return parent

    visit(forest)
    return tuple(edges)


def is_cherry(tree, i, j):
    return path_lengths(tree, max(i, j) + 1)[i][j] == 2


def fixture_rank(d):
    """Equation (33) at a tree-realizable SDP point, with full diagonal."""
    m = len(d)
    tau = path_lengths(trees(m)[-1], m)
    return profile_order(tuple(tuple(Q(1, 2 ** cell) for cell in row) for row in tau))


def matrix(m, random, metric):
    lower, upper = (6, 12) if metric else (-15, 17)
    d = [[Q(0) for _ in range(m)] for _ in range(m)]
    for i, j in combinations(range(m), 2):
        d[i][j] = d[j][i] = Q(random.randint(lower, upper), 4)
    return tuple(map(tuple, d))


def check():
    from math import prod
    for m in range(3, 8):
        assert len(trees(m)) == prod(range(1, 2 * m - 4, 2))

    random = Random(8571)
    strict_minima = strict_two_cherries = terminal_trees = 0
    counts = {"fanout": 0, "width": 0}
    signed_cases = metric_cases = contractions = 0
    first_failure = None
    depth_tables = (
        ((1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1)),
        ((1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 1, 0), (1, 0, 0, 1)),
    )
    assert separation_order(depth_tables)[:2] == [(0, 3), (1, 2)]
    for m in range(3, 8):
        for rep in range(12):
            metric = rep % 2 == 0
            d = matrix(m, random, metric)
            if metric:
                metric_cases += 1
                assert all(d[i][j] <= d[i][k] + d[k][j]
                           for i in range(m) for j in range(m) for k in range(m))
            else:
                signed_cases += 1
            exhaustive = [(tree_score(tree, d), tree) for tree in trees(m)]
            optimum = min(score for score, _ in exhaustive)
            basic = row_bound(d)
            stronger = two_cherry_bound(d)
            assert basic <= stronger <= optimum
            strict_two_cherries += stronger > basic
            if m >= 4:
                state = State(tuple(range(m)), d, Q(0))
                for pair, bound in merge_bounds(state).items():
                    child = contract(state, *pair)
                    contractions += 1
                    assert bound == child.offset + row_bound(child.distance)
                    # Compare every compatible original tree with the quotient,
                    # keeping the original leaves and original edge distances.
                    original = sorted(score for score, tree in exhaustive if is_cherry(tree, *pair))
                    quotient = sorted(child.offset + tree_score(tree, child.distance)
                                      for tree in trees(m - 1))
                    assert original == quotient and bound <= original[0]

            if m <= 6:
                full = beam_search(d, width=900, ranker=fixture_rank)
                assert full.lower == optimum == full.upper
                assert tree_score(tree_edges(full.tree), d) == full.upper
                terminal_trees += 1
            for width, fanout, strengthening in ((1, 1, None), (2, 3, None), (2, 5, two_cherry_bound)):
                result = beam_search(d, width, fanout, fixture_rank, strengthening)
                assert result.lower <= optimum <= result.upper
                assert tree_score(tree_edges(result.tree), d) == result.upper
                strict_minima += result.upper > optimum
                terminal_trees += 1
                counts["fanout"] += result.fanout_exclusions
                counts["width"] += result.width_discards
                if metric and result.upper > optimum and first_failure is None:
                    first_failure = (m, rep, d, result, optimum)
    assert strict_two_cherries and strict_minima and counts["fanout"] and counts["width"]
    print(f"PASS: {metric_cases} metric and {signed_cases} signed cases, "
          f"{contractions} conditional contraction score multisets, {terminal_trees} certified outputs")
    print(f"Strict two-cherry bound improvements: {strict_two_cherries}. "
          f"Fanout/width exclusions: {counts['fanout']}/{counts['width']}. "
          f"Honest nonoptimal outputs: {strict_minima}.")
    print("Metric witness:", first_failure)


if __name__ == "__main__":
    check()
