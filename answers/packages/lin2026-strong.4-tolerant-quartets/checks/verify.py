"""Synthetic exact checks of the template and sample optimization."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from tolerant_quartets import (  # noqa: E402
    alpha, displayed, estimate_distance, canonical_split, sample_agreement,
    subset_optimum, template_groups, tree_distances,
)


def insert(graph, a, b, leaf, node):
    copy = {vertex: set(neighbors) for vertex, neighbors in graph.items()}
    copy[a].remove(b)
    copy[b].remove(a)
    copy[a].add(node)
    copy[b].add(node)
    copy[node] = {a, b, leaf}
    copy[leaf] = {node}
    return copy


def initial():
    return {0: {-1}, 1: {-1}, 2: {-1}, -1: {0, 1, 2}}


def all_trees(n):
    def recurse(graph, leaf):
        if leaf == n:
            yield graph
        else:
            for a in graph:
                for b in graph[a]:
                    if a < b:
                        yield from recurse(insert(graph, a, b, leaf, -leaf), leaf + 1)
    return recurse(initial(), 3)


def generated_tree(n, rand, caterpillar=False):
    graph = initial()
    for leaf in range(3, n):
        if caterpillar:
            a, = graph[leaf-1]
            b = leaf-1
        else:
            a, b = rand.choice([(a,b) for a in graph for b in graph[a] if a < b])
        graph = insert(graph, a, b, leaf, -leaf)
    return graph


def exhaustive_optimum(n, votes):
    return max(
        sum(displayed(metric, (*a, *b)) == (a,b) for a,b in votes)
        for graph in all_trees(n)
        for metric in (tree_distances(graph, range(n)),)
    )


def split_samples():
    rand = Random(48)
    checked = 0
    for n in range(4, 8):
        quartets = tuple(combinations(range(n), 4))
        for repeat in range(8):
            votes = []
            for a,b,c,d in quartets:
                choices = (canonical_split(a,b,c,d), canonical_split(a,c,b,d), canonical_split(a,d,b,c))
                if repeat % 2 == 0 or rand.random() > .4:
                    votes.append(rand.choice(choices))
            assert subset_optimum(n, votes) == exhaustive_optimum(n, votes)
            checked += 1
    return checked


def coarsening_checks():
    rand = Random(89)
    comparisons = 0
    decompositions = 0
    for n in (4, 7, 12, 19, 26, 43):
        leaves = frozenset(range(n))
        for seed in range(3):
            graph = generated_tree(n, rand, seed == 0)
            full_distances = tree_distances(graph, leaves)
            for b in {1, 2, 3, max(1, n//6), max(1, n//4)}:
                groups = template_groups(graph, leaves, b)
                assert sum(map(len, groups)) == n and frozenset.union(*groups) == leaves
                assert max(map(len, groups)) <= 2*b-1 and len(groups) <= 10*n/b
                representative = {leaf:min(group) for group in groups for leaf in group}
                for quartet in combinations(range(n), 4):
                    if len({representative[x] for x in quartet}) < 4:
                        continue
                    a, b1 = displayed(full_distances, quartet)
                    assert canonical_split(*(representative[x] for x in (*a,*b1))) == displayed(
                        full_distances, tuple(representative[x] for x in quartet))
                    comparisons += 1
                decompositions += 1
    return comparisons, decompositions


def virtual_checks():
    taxa = tuple(range(4))
    target = canonical_split(0, 1, 2, 3)
    copies = tuple(product(taxa, range(2)))
    rand = Random(37)
    for _ in range(30):
        coloring = {copy:rand.randrange(4) for copy in copies}
        hits = 0
        for draws in product(copies, repeat=4):
            if len({x for x, _ in draws}) < 4:
                continue
            colors = sorted((x, coloring[x,c]) for x,c in draws)
            (_, a), (_, b), (_, c), (_, d) = colors
            if len({a,b,c,d}) == 4 and canonical_split(a,b,c,d) == target:
                hits += 1
        random_colors = (
            tuple(coloring[x,c] for x,c in zip(taxa, indices))
            for indices in product(range(2), repeat=4)
        )
        real_hits = sum(len(set(cols)) == 4 and canonical_split(*cols) == target
                        for cols in random_colors)
        assert Q(hits,len(copies)**4) == alpha(len(taxa))*Q(real_hits,16)
    oracle = lambda quartet: target
    observed = sample_agreement((0, 1, 2, 3, 3), oracle, {})
    assert observed == Q(2, 5)
    assert estimate_distance(taxa, oracle, 4, seed=9) == 0
    return 30


if __name__ == '__main__':
    a, b = coarsening_checks()
    print(f'PASS: {split_samples()} exhaustive DP optima, {b} template decompositions, '
          f'{a} representative quartets and {virtual_checks()} virtual-copy assignment checks')
