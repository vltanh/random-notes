"""Exact binning of the MP-EST objective and global branch optimization."""

import argparse
import json
from math import exp, log, log1p
from pathlib import Path

from index import Tree
from profiles import indexed, sweep


def backprop(species, node_values):
    """Convert node-depth derivatives to internal edge derivatives."""
    for child in range(len(species.children) - 1, 0, -1):
        node_values[species.parent[child]] += node_values[child]
    return node_values


def value_gradient(species, rows, lengths):
    depth = [0.0] * len(species.children)
    for u in range(1, len(depth)):
        depth[u] = depth[species.parent[u]] + lengths[u]
    node_gradient = [0.0] * len(depth)
    value = 0.0
    for paired, ancestor, congruent, total in rows:
        if not total:
            continue
        elapsed = depth[paired] - depth[ancestor]
        q = 2*exp(-elapsed)/3
        discordant = total - congruent
        value += congruent * log1p(-q) - discordant * (log(3) + elapsed)
        derivative = congruent * q / (1 - q) - discordant
        node_gradient[paired] += derivative
        node_gradient[ancestor] -= derivative
    return value, backprop(species, node_gradient)


def edge_counts(species, rows):
    total = [0] * len(species.children)
    discordant = total.copy()
    for paired, ancestor, agree, n in rows:
        total[paired] += n
        total[ancestor] -= n
        discordant[paired] += n-agree
        discordant[ancestor] -= n-agree
    return backprop(species, total), backprop(species, discordant)


def fit(species, rows, tolerance, iterations):
    """Projected ascent with an objective-gap bound on a certified box."""
    total, discordant = edge_counts(species, rows)
    free = [u for u in range(1, len(total)) if total[u]]
    runaway = [u for u in free if not discordant[u]]
    if runaway:
        return {"increasing_ray_edges": runaway}

    lengths = [0.0] * len(total)
    value, gradient = value_gradient(species, rows, lengths)
    caps = {u: -value/discordant[u] for u in free}

    def certificate():
        return sum(max(gradient[u], 0) * (caps[u]-lengths[u])
                   - min(gradient[u], 0) * lengths[u] for u in free)

    step = 1.0
    for iteration in range(iterations + 1):
        gap = certificate()
        if gap <= tolerance or iteration == iterations:
            return {"log_pseudolikelihood_kernel": value,
                    "objective_gap_bound": gap, "lengths": lengths,
                    "iterations": iteration}
        step *= 2
        while True:
            candidate = lengths.copy()
            for u in free:
                candidate[u] = min(caps[u], max(0.0, lengths[u] + step*gradient[u]))
            trial, new_gradient = value_gradient(species, rows, candidate)
            ascent = sum(gradient[u]*(candidate[u]-lengths[u]) for u in free)
            final_slope = sum(new_gradient[u]*(candidate[u]-lengths[u]) for u in free)
            if final_slope >= ascent / 2:
                lengths, value, gradient = candidate, trial, new_gradient
                break
            step /= 2
    raise AssertionError("iteration loop did not exit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gene_trees", type=Path, help="rooted binary Newick trees")
    parser.add_argument("--species", type=Path, required=True, help="rooted binary species Newick")
    parser.add_argument("--method", choices=("indexed", "sweep"), default="indexed")
    parser.add_argument("--fit", action="store_true")
    parser.add_argument("--iterations", type=int, default=2000)
    parser.add_argument("--tolerance", type=float, default=1e-8)
    args = parser.parse_args()
    try:
        species = Tree(args.species.read_text())
        genes = [Tree(text) for text in args.gene_trees.read_text().split(";") if text.strip()]
        if not genes or len(species.leaves) < 3:
            raise ValueError("need at least one gene tree and three species")
        if args.iterations < 0 or args.tolerance <= 0:
            raise ValueError("need nonnegative iterations and a positive tolerance")
        builder = indexed if args.method == "indexed" else sweep
        rows = builder(species, genes)
        if args.fit:
            result = fit(species, tuple(rows), args.tolerance, args.iterations)
        else:
            value, gradient = value_gradient(species, rows, species.length)
            result = {"log_pseudolikelihood_kernel": value, "gradient": gradient}
    except (OSError, ValueError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
