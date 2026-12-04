"""Broaden a fixed ASTRAL-style cluster family using incomplete gene panels."""

import argparse
from collections import Counter, defaultdict
from itertools import permutations
import json
from math import comb
from pathlib import Path
import re

from panels import joined_clusters
from search import ClusterSearch


def parse(text):
    tokens = re.findall(r"[^(),:;\s]+|[(),:;]", text)
    cursor = 0

    def subtree():
        nonlocal cursor
        token = tokens[cursor]
        cursor += 1
        if token != "(":
            if token in "),:;" or "'" in token or '"' in token:
                raise ValueError("expected plain Newick leaf name")
            result = token
        else:
            children = [subtree()]
            while tokens[cursor] == ",":
                cursor += 1
                children.append(subtree())
            if tokens[cursor] != ")":
                raise ValueError("unclosed Newick group")
            cursor += 1
            if cursor < len(tokens) and tokens[cursor] not in "),:;":
                cursor += 1
            result = tuple(children)
        if cursor < len(tokens) and tokens[cursor] == ":":
            cursor += 2
        return result

    try:
        result = subtree()
        if tokens[cursor:] not in ([], [";"]):
            raise ValueError("unexpected trailing input")
    except IndexError as error:
        raise ValueError("incomplete Newick tree") from error
    return result


def leaves(tree):
    if isinstance(tree, str):
        yield tree
    else:
        for child in tree:
            yield from leaves(child)


def edge_regions(tree, ids):
    names = tuple(leaves(tree))
    if len(set(names)) != len(names):
        raise ValueError("duplicate labels in a tree")
    if not isinstance(tree, tuple) or len(tree) not in (2, 3):
        raise ValueError("expected a binary unrooted tree")
    full = sum(ids[name] for name in names)
    splits, tripartitions = set(), []

    def visit(node, root=False):
        if isinstance(node, str):
            side = ids[node]
        else:
            if not root and len(node) != 2:
                raise ValueError("expected a binary unrooted tree")
            parts = tuple(visit(child) for child in node)
            side = sum(parts)
            if not root or len(parts) == 3:
                arms = parts if root else (*parts, full ^ side)
                tripartitions.append(tuple(sorted(arms)))
        if not root:
            splits.add(min(side, full ^ side))
        return side

    visit(tree, True)
    return full, splits, tripartitions


PERMUTATIONS = tuple(permutations(range(3)))


def native_weight(a, b):
    """Quartets jointly anchored by the two tripartitions, before halving."""
    if not all(a):
        return 0
    ints = [[(x & y).bit_count() for y in b] for x in a]
    value = 0
    for i, j, k in PERMUTATIONS:
        x, y, z = ints[0][i], ints[1][j], ints[2][k]
        value += comb(x, 2)*y*z + x*comb(y, 2)*z + x*y*comb(z, 2)
    return value


def expand(gene_trees, seed, budget=None):
    taxa = tuple(sorted(set(name for gene in gene_trees for name in leaves(gene))))
    ids = {name: 1 << i for i, name in enumerate(taxa)}
    full = (1 << len(taxa)) - 1
    panels = defaultdict(Counter)
    weights = Counter()
    for gene in gene_trees:
        present, splits, arms = edge_regions(gene, ids)
        panels[present].update(splits)
        weights.update(arms)
    seed_present, seed_splits, _ = edge_regions(seed, ids)
    if seed_present != full:
        raise ValueError("seed and gene-tree taxon union must agree")
    seed_clusters = seed_splits | {full ^ side for side in seed_splits}
    search = ClusterSearch(full, lambda parts: sum(native_weight(parts, arm) * f
                                                   for arm, f in weights.items()))
    search.optimize_batch(seed_clusters)
    before = search.scores[full]
    proposals = joined_clusters(panels, full, budget)
    stats = search.optimize_batch(proposals)
    after = search.scores[full]
    assert before % 2 == 0 and after % 2 == 0
    return {"initial_quartet_agreement": before // 2, "quartet_agreement": after // 2,
            "species_tree": search.tree(taxa), **stats}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gene_trees", type=Path, help="semicolon-separated Newick gene trees")
    parser.add_argument("--seed", type=Path, required=True, help="one complete seed species tree")
    parser.add_argument("--budget", type=int, help="maximum proposed splits per panel pair")
    args = parser.parse_args()
    if args.budget is not None and args.budget < 0:
        parser.error("budget must be nonnegative")
    try:
        genes = [parse(t) for t in args.gene_trees.read_text().split(";") if t.strip()]
        if not genes:
            raise ValueError("provide at least one gene tree")
        answer = expand(genes, parse(args.seed.read_text()), args.budget)
    except (OSError, ValueError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
