"""Compare refinement and probability recursions with full finite enumeration."""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from cover import (block_guarantee, block_probability, edge_model, freeze, leaves,
                   split_targets, topology_free, transition, worst_refinement)


def spectral(initial, final, q):
    rates = [n * (n - 1) // 2 for n in range(final, initial + 1)]
    numerator = prod(rates[1:])
    return sum(Fraction(numerator, prod(other - rate for other in rates if other != rate)) *
               q ** rate for rate in rates)


def all_joins(children):
    if len(children) == 1:
        yield children[0]
        return
    rest = set(range(1, len(children)))
    for a_size in range(len(children) - 1):
        for choice in combinations(sorted(rest), a_size):
            a = (children[0],) + tuple(children[i] for i in choice)
            b = tuple(children[i] for i in sorted(rest - set(choice)))
            for left, right in product(all_joins(a), all_joins(b)):
                yield left, right


def refinements(tree):
    if isinstance(tree, str):
        yield tree
    else:
        for children in product(*(refinements(child) for child in tree)):
            yield from all_joins(children)


def literal_distribution(tree, q_for, target_edges):
    """Weight each possible global array of internal-edge counts directly."""
    edges = {}

    def register(part):
        taxa = frozenset(leaves(part))
        if not isinstance(part, str):
            left, right = (register(child) for child in part)
            edges[taxa] = left, right
        return taxa

    for child in tree:
        register(child)
    law = Counter()
    for result in product(*(range(1, len(side) + 1) for side in edges)):
        counts = dict(zip(edges, result, strict=True))
        weight = Fraction(1)
        for side, (left, right) in edges.items():
            entering = counts.get(left, 1) + counts.get(right, 1)
            exiting = counts[side]
            if exiting > entering:
                weight = 0
                break
            weight *= spectral(entering, exiting, q_for(side))
        if weight:
            complete = {side for side, count in counts.items() if count == 1}
            mask = sum(1 << i for i, target in enumerate(target_edges) if target & complete)
            law[mask] += weight
    assert sum(law.values()) == 1
    return law


def literal_cover(law, loci, wanted):
    covered = Counter({0: Fraction(1)})
    for _ in range(loci):
        next_covered = Counter()
        for before, older in covered.items():
            for newer, weight in law.items():
                next_covered[before | newer] += older * weight
        covered = next_covered
    return sum(weight for mask, weight in covered.items() if mask & wanted == wanted)


def exact_examples():
    transition_count = 0
    for q in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(4, 5), Fraction(1)):
        for initial in range(1, 9):
            for final in range(1, initial + 1):
                assert transition(initial, final, q) == spectral(initial, final, q)
                transition_count += 1

    tree_count = block_checks = strict_block = 0
    for n in range(4, 7):
        q = Fraction(1, 2)
        for tree in refinements(tuple("abcdef"[:n])):
            q_for = edge_model(tree, q)
            targets = list(split_targets(tree).values())
            assert len(targets) == n - 3
            literal = literal_distribution(tree, q_for, targets)
            for loci in (1, 2, 4):
                full = literal_cover(literal, loci, (1 << len(targets)) - 1)
                assert block_probability(tree, q_for, loci, targets) == full
                exact_product = Fraction(1)
                for index, target in enumerate(targets):
                    exact_one = literal_cover(literal, loci, 1 << index)
                    assert block_probability(tree, q_for, loci, [target]) == exact_one
                    exact_product *= exact_one
                    block_checks += 1
                low, topology_free_product = topology_free(n, q, loci)
                assert full >= exact_product >= topology_free_product >= low
                if full > exact_product:
                    strict_block += 1
            tree_count += 1
    return transition_count, tree_count, block_checks, strict_block


def exact_frontiers():
    shapes = [
        tuple("abcde"),
        tuple("abcdef"),
        (("a", "b"), "c", "d", "e", "f"),
        (("a", "b"), ("c", "d"), "e", "f"),
        (("a", "b", "c"), "d", "e", "f"),
        (("a", "b", "c"), ("d", "e", "f"), "g"),
        ((("a", "b"), "c", "d"), ("e", "f"), "g"),
    ]
    comparisons = 0
    strict_partial = 0
    for shape in shapes:
        base = Fraction(1, 2)
        lengths = {frozenset(["a", "b"]): Fraction(1, 3)} if ("a", "b") in shape else {}
        q_for = edge_model(shape, base, lengths)
        trees = list(refinements(shape))
        for loci in (1, 3):
            actual, witness = worst_refinement(shape, q_for, loci)
            brute = min(block_guarantee(tree, q_for, loci, 1) for tree in trees)
            assert actual == brute == block_guarantee(witness, q_for, loci, 1)
            assert sorted(leaves(witness)) == sorted(leaves(shape))
            assert actual >= topology_free(len(leaves(shape)), base, loci)[1]
            strict_partial += int(actual > topology_free(len(leaves(shape)), base, loci)[1])
            comparisons += len(trees)

    unresolved = freeze(list("abcdef"))
    two_cherries = freeze([["a", "b"], ["c", "d"], "e", "f"])
    example = []
    q = Fraction(1, 2)
    for topology in (unresolved, two_cherries):
        q_for = edge_model(topology, q)
        lower, witness = worst_refinement(topology, q_for, 2)
        example.append((lower, witness))
    assert example[1][0] > example[0][0]

    known_root = freeze([["a", "b", "c"], ["d", "e", "f"]])
    confidence = Fraction(9, 10)
    published_loci = next(n for n in range(1, 9) if topology_free(6, q, n)[0] >= confidence)
    budgets = [published_loci]
    for topology in (unresolved, known_root):
        q_for = edge_model(topology, q)
        budgets.append(next(n for n in range(1, 9)
                            if worst_refinement(topology, q_for, n)[0] >= confidence))
    assert budgets == [7, 7, 5]

    return comparisons, strict_partial, [str(probability) for probability, _ in example], budgets


if __name__ == "__main__":
    transitions, trees, blocks, strict_blocks = exact_examples()
    refinements_tested, strict_partial, example, budgets = exact_frontiers()
    print(json.dumps({
        "spectral_kernel_entries": transitions,
        "fully_resolved_trees": trees,
        "single_block_calculations": blocks,
        "strict_joint_refinement_examples": strict_blocks,
        "candidate_refinements": refinements_tested,
        "strict_partial_topology_comparisons": strict_partial,
        "two_locus_six_taxon_worst_products": example,
        "six_taxon_90_percent_loci_published_unknown_known_root": budgets,
    }, indent=2, sort_keys=True))
