"""Exact constrained species-tree optimization for fixed tagged multicopy genes."""

import argparse
from functools import cache
import json
from pathlib import Path

from tagged import PackedGene, parse


def encode(labels, indices):
    mask = 0
    for leaf in labels:
        mask |= 1 << indices[leaf]
    return mask


def optimize(genes, candidates, seed_complete=False):
    taxa = tuple(sorted(set().union(*(tree.species for tree in genes))))
    if len(taxa) < 4:
        raise ValueError("need at least four species across the gene trees")
    ids = {name: i for i, name in enumerate(taxa)}
    full = (1 << len(taxa)) - 1
    clusters = {encode(cluster, ids) for cluster in candidates}
    if seed_complete:
        for gene in genes:
            if len(gene.species) != len(taxa) or len(gene.children) != 2 * len(taxa) - 1:
                continue
            if "D" in gene.tags:
                continue
            masks = [0] * len(gene.children)
            for u in range(len(masks) - 1, -1, -1):
                if gene.children[u]:
                    left, right = gene.children[u]
                    masks[u] = masks[left] | masks[right]
                else:
                    masks[u] = 1 << ids[gene.labels[u]]
            clusters.update(masks)
    clusters.discard(0)
    clusters.add(full)
    scores = {1 << i: 0 for i in range(len(taxa))}
    decisions = {}
    clusters.update(scores)

    @cache
    def weight(groups):
        colors = {name: next(j for j, group in enumerate(groups) if group & (1 << i))
                  for name, i in ids.items()}
        return sum(gene.weight(colors) for gene in genes)

    for parent in sorted(clusters - scores.keys(), key=lambda mask: (mask.bit_count(), mask)):
        alternatives = []
        for left, left_score in scores.items():
            if left & parent != left:
                continue
            right = parent ^ left
            if left >= right or right not in scores:
                continue
            groups = tuple(sorted((left, right, full ^ parent)))
            alternatives.append((left_score + scores[right] + weight(groups), left, right))
        if alternatives:
            score, left, right = max(alternatives)
            scores[parent] = score
            decisions[parent] = left, right
    if full not in scores:
        raise ValueError("candidate clusters have no complete species-tree decomposition")

    def traceback(mask):
        if mask not in decisions:
            return taxa[mask.bit_length() - 1]
        return "(" + ",".join(traceback(child) for child in decisions[mask]) + ")"

    return scores[full], traceback(full) + ";"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gene_trees", type=Path, help="D-tagged rooted Newick gene trees")
    parser.add_argument("--mapping", type=Path, help="tab-separated gene-label to species names")
    parser.add_argument("--clusters", type=Path, help="JSON array of admissible species clusters")
    parser.add_argument("--seed-complete", action="store_true",
                        help="add clusters from complete single-copy all-speciation families")
    args = parser.parse_args()
    try:
        mapping = (dict(line.split("\t") for line in args.mapping.read_text().splitlines() if line)
                   if args.mapping else {})
        genes = [PackedGene(*parse(tree, mapping))
                 for tree in args.gene_trees.read_text().split(";") if tree.strip()]
        if not genes:
            raise ValueError("provide at least one tagged gene tree")
        candidates = json.loads(args.clusters.read_text()) if args.clusters else []
        if args.clusters is None and not args.seed_complete:
            raise ValueError("supply --clusters, --seed-complete, or both")
        score, tree = optimize(genes, candidates, args.seed_complete)
    except (OSError, ValueError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps({"equivalence_quartet_score": score, "species_tree": tree}, indent=2))


if __name__ == "__main__":
    main()
