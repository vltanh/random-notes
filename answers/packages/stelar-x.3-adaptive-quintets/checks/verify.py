"""Reproduce finite exact and synthetic checks using only the standard library."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from adapter import estimate
from msc import LOCAL, PATTERN, PATTERNS, ROOTINGS, fit_quintet, merge, msc_vector, survivors
from trees import Tree, edge, find_root, newick, outgroup, reconstruct, restrict


def signature(tree):
    return tuple(tree.quartet(q) for q in combinations(sorted(tree.taxa), 4))


def canonical(rooted):
    if not isinstance(rooted, tuple):
        return rooted
    return tuple(sorted((canonical(child) for child in rooted), key=str))


def check_search(results):
    trees = [Tree.star("012")]
    for leaf in "3456":
        trees = [tree.insert(chosen, leaf) for tree in trees for chosen in tree.edges()]
        n = len(trees[0].taxa)
        assert len({signature(tree) for tree in trees}) == len(trees)
        for tree in trees:
            count = 0

            def quartet(query):
                nonlocal count
                count += 1
                return tree.quartet(query)

            recovered = reconstruct(tree.taxa, quartet)
            assert signature(recovered) == signature(tree)
            assert count <= sum((2 * i - 6).bit_length() for i in range(4, n + 1))
            results["backbones"] += 1
            if n < 5:
                continue
            for chosen in tree.edges():
                count = 0
                rooted = tree.rooted(chosen)

                def quintet(query):
                    nonlocal count
                    count += 1
                    return restrict(rooted, set(query))

                result = find_root(tree, quintet)
                assert result == chosen
                assert count <= (2 * n - 4).bit_length()
                results["root_edges"] += 1
            for query in combinations(sorted(tree.taxa), 5):
                covered = 0
                for v in tree.adjacent.keys() - tree.labels.keys():
                    # Compare rooted restrictions of all three incident edges.
                    roots = {canonical(restrict(tree.rooted(edge(v, w)), set(query)))
                             for w in tree.adjacent[v]}
                    assert len(roots) in (1, 3)
                    covered += len(roots) == 3
                    results["internal_vertex_quintets"] += 1
                assert covered == 3


def check_msc(results):
    assert len(ROOTINGS) == 105 and len(PATTERNS) == 15
    assert set(Counter(PATTERN.values()).values()) == {7}
    grid = (F(1, 3), F(2, 3))
    for x in (*grid, F(1, 2)):
        for r in range(1, 6):
            probs = tuple(survivors(r, j, x) for j in range(1, r + 1))
            assert min(probs) > 0 and sum(probs) == 1
            results["lineage_distributions"] += 1
        assert survivors(2, 2, x) == x
        assert survivors(3, 2, x) == F(3, 2) * (x - x**3)
    for topology in ROOTINGS:
        for coordinates in product(grid, repeat=3):
            model = msc_vector(topology, coordinates)
            assert sum(model) == 1 and min(model) > 0
            assert fit_quintet(PATTERN[topology], model, grid) == topology
            results["exact_quintet_fits"] += 1
    # Deleting leaf 4 suppresses one internal vertex on the branch
    # connecting the two cherries of the induced 01|23 quartet.
    topology = (("0", "1"), (("2", "3"), "4"))
    # Internal branch preorder is (01), ((23)4), (23). The rooted MRCA of the quartet
    # is unchanged, so the effective second cherry length sums the last two edges.
    x, z, y = F(1, 3), F(1, 2), F(2, 3)
    model = msc_vector(topology, (x, z, y))
    marginals = tuple(sum(p for pattern, p in zip(PATTERNS, model) if pattern[0] == i)
                      for i in range(1, 4))
    assert marginals == (1 - 2*x*y*z/3, x*y*z/3, x*y*z/3)
    results["quartet_marginals"] += 1


def test_adapter(results):
    rng = Random(19)
    grid = (F(1, 3), F(2, 3))
    for topology in (("0", ("1", ("2", ("3", "4")))),
                     (("0", "1"), ("2", ("3", "4")))):
        vector = msc_vector(topology, (F(1, 3), F(2, 3), F(1, 3)))
        one_gene_per_pattern = {PATTERN[tree]: Tree.newick(newick(tree)) for tree in ROOTINGS}
        genes = rng.choices(list(one_gene_per_pattern[p] for p in PATTERNS),
                            weights=vector, k=500)
        estimated = estimate(genes, grid)
        assert canonical(estimated) == canonical(topology)
        results["sampled_adapter_runs"] += 1
        out = outgroup(topology, ("0", "1", "2"))
        assert out in ("0", "2")
    # Stratify by the omitted taxon and use rounded exact quintet frequencies.
    # Removing one leaf from any cherry preserves all remaining internal durations.
    expected = (("0", "1"), (("2", "3"), ("4", "5")))
    genes = []
    for query in combinations("012345", 5):
        def recode(tree):
            if isinstance(tree, tuple):
                return merge(*(recode(child) for child in tree))
            return str(query.index(tree))

        def decode(tree):
            if isinstance(tree, tuple):
                return tuple(decode(child) for child in tree)
            return query[int(tree)]

        induced = recode(restrict(expected, set(query)))
        vector = msc_vector(induced, (F(1, 3),) * 3)
        for pattern, probability in zip(PATTERNS, vector):
            model_tree = next(tree for tree in ROOTINGS if PATTERN[tree] == pattern)
            gene = Tree.newick(newick(decode(model_tree)))
            genes.extend([gene] * round(5000 * probability))
    estimated = estimate(genes, tuple(F(1, 3)**k for k in range(1, 4)))
    assert canonical(estimated) == canonical(expected)
    results["rounded_marginal_adapter_runs"] += 1
    assert Tree.newick("((0:1,1:1)80:2,(2:1,(3:1,4:1):1):2);").quintet(LOCAL) in PATTERNS
    try:
        estimate([], grid)
    except ValueError:
        results["empty_sample_rejections"] += 1
    else:
        raise AssertionError("empty input should be rejected")


if __name__ == "__main__":
    result = Counter()
    check_search(result)
    check_msc(result)
    test_adapter(result)
    print(json.dumps(result, indent=2, sort_keys=True))
