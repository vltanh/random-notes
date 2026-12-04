"""Compare transition weights with exhaustive copy choices and tree search."""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from weights import anchored_transition, rooted_transition, solve


def random_gene(rng, species):
    children = {}
    labels = {}
    for i, s in enumerate(species):
        children[i] = ()
        labels[i] = s
    lineages = list(children)
    while len(lineages) > 1:
        width = rng.randint(2, min(5, len(lineages)))
        chosen = tuple(lineages.pop(rng.randrange(len(lineages))) for _ in range(width))
        v = len(children)
        children[v] = chosen
        lineages.append(v)
    tags = {v for v in children if children[v] and rng.randrange(2)}
    return children, labels, lineages[0], tags


def ancestry(children, root):
    order = [root]
    parent = {root: None}
    for v in order:
        for u in children[v]:
            parent[u] = v
            order.append(u)
    paths = {}
    for v in order:
        paths[v] = (v,) if parent[v] is None else (v,) + paths[parent[v]]
    return paths


def exhaustive(gene, A, B, o):
    children, labels, root, tags = gene
    paths = ancestry(children, root)
    copies = defaultdict(list)
    for leaf, s in labels.items():
        copies[s].append(leaf)

    def lca(*leaves):
        shared = set.intersection(*(set(paths[v]) for v in leaves))
        return next(v for v in paths[leaves[0]] if v in shared)

    def dist(u, v):
        return len(paths[u]) + len(paths[v]) - 2 * len(set(paths[u]) & set(paths[v]))

    total = [Fraction(0)] * 3
    for first, second in ((A, B), (B, A)):
        for u, v in combinations(sorted(first & copies.keys()), 2):
            for t in second & copies.keys():
                triples = list(product(copies[u], copies[v], copies[t]))
                for a, b, c in triples:
                    lower, upper = lca(a, b), lca(a, b, c)
                    if lower != upper:
                        total[0] += Fraction(1, len(triples))
                        if lower in tags and upper in tags:
                            total[1] += Fraction(1, len(triples))
                    for d in copies[o]:
                        sums = (dist(a, b) + dist(c, d),
                                dist(a, c) + dist(b, d),
                                dist(a, d) + dist(b, c))
                        if sums[0] < min(sums[1:]):
                            total[2] += Fraction(1, len(triples) * len(copies[o]))
    return tuple(total)


@lru_cache(None)
def shapes(leaves):
    if len(leaves) == 1:
        return (next(iter(leaves)),)
    order = sorted(leaves)
    left = [frozenset(a) for k in range(1, len(order)) for a in combinations(order, k)
            if a[0] == order[0]]
    return tuple((x, y) for a in left for x in shapes(a) for y in shapes(leaves - a))


def tree_transitions(t):
    if isinstance(t, str):
        return frozenset({t}), []
    A, left, = tree_transitions(t[0])
    B, right, = tree_transitions(t[1])
    return A | B, [(A, B)] + left + right


def check_dp(rng):
    taxa = frozenset("abcde")
    trees = shapes(taxa)
    candidates = set(s for t in trees for s in tree_transitions(t)[1])
    genes = [random_gene(rng, "abcdeeaa"), random_gene(rng, "abbccde"),
             random_gene(rng, "aabcdee")]

    def kernel(a, b):
        return sum(rooted_transition(*gene[:3], a, b)[0] for gene in genes)

    score, tree = solve(taxa, candidates, kernel)
    expected = {t: sum(sum(exhaustive(gene, a, b, "o")[0] for gene in genes)
                       for a, b in tree_transitions(t)[1]) for t in trees}
    assert score == expected[tree] == max(expected.values())
    return len(trees)


def main():
    rng = Random(36429)
    marked = 0
    copy_sets = 0
    for _ in range(400):
        species = list("abcdefgo")
        chosen = [s for s in species if rng.randrange(5)]
        if len(chosen) < 3:
            chosen = species[:3]
        gene = random_gene(rng, chosen + rng.choices(chosen, k=rng.randrange(12)))
        colors = [rng.randrange(2) for _ in species[:-1]]
        A = {s for s, c in zip(species, colors) if c == 0}
        B = set(species[:-1]) - A
        target = exhaustive(gene, A, B, "o")
        assert rooted_transition(*gene[:3], A, B, gene[3]) == target[:2]
        assert anchored_transition(*gene[:3], A, B, "o") == target[2]
        marked += int(target[1] > 0)
        copy_sets += int(target[2] > 0)
    assert marked > 0 and copy_sets > 0
    print(f"400 exact rooted/orthology/anchored transition comparisons; {marked} with marked signal")
    print(f"Candidate DP verified against all {check_dp(rng)} rooted trees on five species")


if __name__ == "__main__":
    main()
