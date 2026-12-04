"""Compare the common-anchor formula and exact generator solver with enumeration."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from representative import (common_anchor_closure, common_anchor_relation,
                            minimum_common_anchor_arcs, reachability)


def literal_plus(leaves, starting):
    """Literal saturation with the paper's reflexive, transitive and cross rules."""
    support = {p for edge in starting for p in edge} | {frozenset([leaf]) for leaf in leaves}
    current = set(starting) | {(p, p) for p in support}
    while True:
        previous_size = len(current)
        current |= {(p, q) for p, m in current for n, q in current if m == n}
        for target in support:
            sources = set().union(*(p for p, q in current if q == target))
            current.update((p, target) for p in support if p <= sources)
        if len(current) == previous_size:
            return current


def subsets(arcs):
    for size in range(len(arcs) + 1):
        yield from combinations(arcs, size)


def literal_binary_tree(leaves, arcs):
    """Build a binary tree along a linear extension of the SCC order."""
    reach = reachability(leaves, arcs)
    unprocessed = set(leaves)
    current_tree = "z"
    while unprocessed:
        topologically_first = min(x for x in unprocessed
                                  if not any(x in reach[y] and y not in reach[x]
                                             for y in unprocessed))
        group = sorted(y for y in unprocessed
                       if y in reach[topologically_first] and topologically_first in reach[y])
        subtree = group[0]
        for next_leaf in group[1:]:
            subtree = subtree, next_leaf
        current_tree = current_tree, subtree
        unprocessed.difference_update(group)
    return current_tree


def verifies_input_realization(leaves, arcs):
    tree = literal_binary_tree(leaves, arcs)
    ranks = {}

    def path_to_anchor(subtree, depth):
        if isinstance(subtree, str):
            return
        left, right = subtree
        for leaf in descend(right):
            ranks[leaf] = depth
        path_to_anchor(left, depth + 1)

    def descend(subtree):
        if isinstance(subtree, str):
            yield subtree
        else:
            for child in subtree:
                yield from descend(child)

    path_to_anchor(tree, 0)
    reach = reachability(leaves, arcs)
    for a, b in arcs:
        if a in reach[b]:
            assert ranks[a] == ranks[b]
        else:
            assert ranks[a] > ranks[b]


def graph_checks():
    results = Counter()
    for n in range(1, 5):
        leaves = list("abcd"[:n])
        arcs = list(permutations(leaves, 2))
        for graph in subsets(arcs):
            relation = common_anchor_relation("z", leaves, graph)
            assert common_anchor_closure("z", leaves, graph) == literal_plus(["z", *leaves], relation)
            verifies_input_realization(leaves, graph)
            results["full_closure_formulae"] += 1
            results["binary_tree_realizations"] += 1
            if n == 4:
                continue
            check_generator(leaves, graph, results)
    return results


def check_generator(leaves, graph, results):
    original = literal_plus(["z", *leaves], common_anchor_relation("z", leaves, graph))
    reach = reachability(leaves, graph)
    best = None
    for candidate in subsets(graph):
        closed = literal_plus(["z", *leaves], common_anchor_relation("z", leaves, candidate))
        same_reach = reachability(leaves, candidate) == reach
        assert (closed == original) == same_reach
        results["subset_equivalences"] += 1
        if same_reach:
            best = len(candidate) if best is None else min(best, len(candidate))

    optimum = minimum_common_anchor_arcs(leaves, graph)
    chosen = common_anchor_relation("z", leaves, optimum)
    assert set(optimum) <= set(graph) and len(optimum) == best
    assert literal_plus(["z", *leaves], chosen) == original
    results["smallest_generators"] += 1


def restricted_hardness_fixtures():
    leaves = tuple("abc")
    yes = {("a", "b"), ("b", "c"), ("c", "a"), ("b", "a")}
    no = {("a", "b"), ("b", "a"), ("a", "c"), ("c", "a")}
    for arcs in (yes, no):
        assert all(len(seen) == len(leaves) for seen in reachability(leaves, arcs).values())
    assert len(minimum_common_anchor_arcs(leaves, yes)) == 3
    assert len(minimum_common_anchor_arcs(leaves, no)) == 4
    # Combining nontrivial SCCs across a condensation with a transitive arc.
    letters = tuple("abcdef")
    disjoint_cycles = {("a", "b"), ("b", "a"), ("d", "e"), ("e", "d")}
    graph = disjoint_cycles | {("b", "c"), ("c", "d"), ("a", "e"), ("d", "f"), ("c", "f")}
    assert minimum_common_anchor_arcs(letters, graph, maximum_scc=2) == (
        disjoint_cycles | {("b", "c"), ("c", "d"), ("d", "f")})


if __name__ == "__main__":
    counts = graph_checks()
    rng = random.Random(27065)
    leaves = tuple("abcd")
    choices = list(permutations(leaves, 2))
    for _ in range(48):
        check_generator(leaves, rng.sample(choices, rng.randint(1, 8)), counts)
    restricted_hardness_fixtures()
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
