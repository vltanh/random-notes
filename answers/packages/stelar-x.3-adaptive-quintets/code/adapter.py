"""Infer a rooted species tree directly from unrooted binary Newick trees."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path

from msc import PATTERNS, fit_quintet
from trees import Tree, find_root, newick, reconstruct


def estimate(gene_trees, grid, backbone=None):
    if not gene_trees:
        raise ValueError("provide at least one gene tree")
    taxa = set().union(*(tree.taxa for tree in gene_trees))
    if len(taxa) < 5:
        raise ValueError("need at least five distinct taxa")
    if backbone is not None and backbone.taxa.keys() != taxa:
        raise ValueError("given backbone and gene-tree union must have the same taxa")

    def counts(query, observe):
        present = [tree for tree in gene_trees if all(leaf in tree.taxa for leaf in query)]
        if not present:
            raise ValueError(f"no gene tree contains queried taxa {query}")
        return Counter(observe(tree, query) for tree in present), len(present)

    def quartet(query):
        frequencies, _ = counts(query, Tree.quartet)
        return max(range(1, 4), key=frequencies.__getitem__)

    if backbone is None:
        backbone = reconstruct(taxa, quartet)

    @cache
    def quintet(query):
        observed, total = counts(query, Tree.quintet)
        vector = tuple(Fraction(observed[pattern], total) for pattern in PATTERNS)
        fitted = fit_quintet(backbone.quintet(query), vector, grid)

        def recode(tree):
            if isinstance(tree, tuple):
                return tuple(recode(child) for child in tree)
            return query[int(tree)]

        return recode(fitted)

    return backbone.rooted(find_root(backbone, quintet))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gene_trees", type=Path, help="semicolon-separated Newick trees")
    parser.add_argument("--grid", required=True, help="comma-separated rational survival coordinates")
    parser.add_argument("--backbone", type=Path, help="optional unrooted binary species topology")
    args = parser.parse_args()
    try:
        genes = [Tree.newick(tree) for tree in args.gene_trees.read_text().split(";")
                 if tree.strip()]
        backbone = Tree.newick(args.backbone.read_text()) if args.backbone else None
        grid = tuple(Fraction(x) for x in args.grid.split(","))
        result = estimate(genes, grid, backbone)
    except (OSError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(newick(result) + ";")


if __name__ == "__main__":
    main()
