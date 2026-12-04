"""Compare the signature DP with literal edge subsets and all legal merges."""
from collections import Counter
from functools import cache
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from frontier import Tree, improvements


@cache
def shapes(leaves):
    if leaves == 1:
        return (1,)
    return tuple((a, b) for i in range(1, leaves // 2 + 1)
                 for ia, a in enumerate(shapes(i)) for ib, b in enumerate(shapes(leaves - i))
                 if i < leaves - i or ia <= ib)


def labeled(shape):
    vertex = 0

    def visit(node):
        nonlocal vertex
        if node == 1:
            vertex += 1
            return f"t{vertex}"
        return tuple(visit(child) for child in node)
    return visit(shape)


def caterpillar(n):
    return labeled(tuple_caterpillar(n))


def tuple_caterpillar(n):
    result = 1
    for _ in range(n - 1):
        result = 1, result
    return result


def literal_components(tree):
    """Use incidence and connectivity, independently of the signature formula."""
    all_incident = Counter(v for edge in tree.edges for v in edge)
    legal = {}
    for subset in range(1, 1 << len(tree.edges)):
        incidence = Counter(v for i, edge in enumerate(tree.edges)
                            if (subset >> i) & 1 for v in edge)
        # A subgraph of a tree is connected iff its vertex count is one more
        # than its edge count.
        if len(incidence) != subset.bit_count() + 1:
            continue
        boundary = frozenset(v for v in incidence
                             if v == tree.root or incidence[v] < all_incident[v])
        if 1 <= len(boundary) <= 2:
            legal[subset] = boundary
    return legal


def literal_splits(component, legal):
    anchor = component & -component
    left = (component - 1) & component
    while left:
        if left & anchor and left in legal and (component ^ left) in legal:
            yield left, component ^ left
        left = (left - 1) & component


def literal_frontier(tree, legal):
    @cache
    def realizations(component):
        if component.bit_count() == 1:
            return frozenset([(0, 0)])
        best_at_height = {}
        for left, right in literal_splits(component, legal):
            penalty = int(len(legal[left]) == len(legal[right]) == 2)
            for lh, lv in realizations(left):
                for rh, rv in realizations(right):
                    height = max(lh, rh) + 1
                    count = lv + rv + penalty
                    best_at_height[height] = min(count, best_at_height.get(height, count))
        return frozenset(best_at_height.items())

    frontier = []
    for height, count in sorted(realizations((1 << len(tree.edges)) - 1)):
        if not frontier or count < frontier[-1][1]:
            frontier.append((height, count))
    return frontier


def verify_literal_shapes():
    counts = Counter()
    for size in range(2, 9):
        for shape in shapes(size):
            tree = Tree(labeled(shape))
            edge_indices = {edge: i for i, edge in enumerate(tree.edges)}
            encoded = {
                signature: sum(1 << edge_indices[edge] for edge in tree.edge_set(signature))
                for signature in tree.signatures()
            }
            literal = literal_components(tree)
            assert len(encoded) == len(literal)
            assert all(literal[mask] == {v for v, _ in signature} and tree.size(signature) == mask.bit_count()
                       for signature, mask in encoded.items())
            assert set(encoded.values()) == set(literal)
            counts["literal_components"] += len(literal)
            for signature, mask in encoded.items():
                actual = {frozenset((encoded[left], encoded[right]))
                          for left, right in tree.splits(signature)}
                expected = {frozenset((left, right)) for left, right in literal_splits(mask, literal)}
                assert actual == expected
                counts["literal_legal_joins"] += len(expected)

            minima = tree.minimum_by_height(len(tree.edges) - 1)
            frontier = improvements(minima)
            assert frontier == literal_frontier(tree, literal)
            for cap, plan in minima.items():
                if plan is None:
                    continue
                assert plan.height <= cap
                assert plan.type_v_count >= max(0, tree.longest_path() - cap)
                schedule = tree.schedule(plan)
                got = check_schedule(schedule, literal, edge_indices)
                assert got == ((1 << len(tree.edges)) - 1, plan.height, plan.type_v_count)
                counts["reconstructed_schedules"] += 1
            counts["species_shapes"] += 1
    return counts


def check_schedule(plan, legal, indices):
    if "edge" in plan:
        return 1 << indices[tuple(plan["edge"])], 0, 0
    left, right = (check_schedule(child, legal, indices) for child in plan["children"])
    a, ah, av = left
    b, bh, bv = right
    assert not a & b and a | b in legal
    expensive = len(legal[a]) == len(legal[b]) == 2
    assert expensive == plan["type_v"]
    return a | b, 1 + max(ah, bh), av + bv + int(expensive)


def tradeoff_examples():
    examples = {}
    for size in (8, 16, 32):
        tree = Tree(caterpillar(size))
        minima = tree.minimum_by_height(size)
        trace = improvements(minima)
        path = size - 1
        first_feasible = 1 + (path - 1).bit_length()
        assert trace == [(cap, path - cap) for cap in range(first_feasible, path + 1)]
        examples[str(size)] = trace
    tree_input = json.loads((Path(__file__).resolve().parents[1] /
                             "examples/two-four-tip-caterpillars.json").read_text())
    paired = Tree(tree_input)
    doubled = improvements(paired.minimum_by_height(7))
    assert doubled == [(4, 2), (5, 0)]
    return examples, doubled


if __name__ == "__main__":
    results = dict(verify_literal_shapes())
    results["caterpillar_frontiers"], results["paired_caterpillar_frontier"] = tradeoff_examples()
    print(json.dumps(results, indent=2, sort_keys=True))
