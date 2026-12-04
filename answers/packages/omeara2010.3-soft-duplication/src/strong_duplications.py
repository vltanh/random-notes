"""Exact Brownie conflict score over binary refinements of rooted gene trees."""

import argparse
from fractions import Fraction
import json


class SpeciesIndex:
    """Preorder intervals and binary-lifting LCA queries on a binary species tree."""

    def __init__(self, tree):
        self.leaves = {}
        self.terminal = []
        self.end = []
        parent = []
        pending = [(tree, 0, None)]
        while pending:
            clade, par, close = pending.pop()
            if close is not None:
                self.end[close] = len(parent)
                continue
            i = len(parent)
            parent.append(par)
            self.end.append(None)
            self.terminal.append(isinstance(clade, str))
            if self.terminal[i]:
                if clade in self.leaves:
                    raise ValueError(f"repeated species: {clade}")
                self.leaves[clade] = i
                self.end[i] = i+1
            else:
                if not isinstance(clade, (list, tuple)) or len(clade) != 2:
                    raise ValueError("species tree must be rooted and binary")
                pending.append((None, None, i))
                pending.extend((child, i, None) for child in reversed(clade))
        self.lift = [parent]
        for _ in range(1, len(parent).bit_length()):
            last = self.lift[-1]
            self.lift.append([last[q] for q in last])

    def ancestor(self, a, b):
        return a <= b < self.end[a]

    def lca(self, a, b):
        if self.ancestor(a, b):
            return a
        if self.ancestor(b, a):
            return b
        for table in reversed(self.lift):
            if not self.ancestor(table[a], b):
                a = table[a]
        return self.lift[0][a]


def join_all(forest):
    if not forest:
        raise ValueError("empty forest")
    while len(forest) > 1:
        pairs = [(forest[i], forest[i+1]) for i in range(0, len(forest)-1, 2)]
        if len(forest) % 2:
            pairs.append(forest[-1])
        forest = pairs
    return forest[0]


def local_refinement(index, children):
    """Return the LCA, a minimizing witness, and the two local score extrema."""
    if len(children) == 2:
        (a, first), (b, second) = children
        ancestor = index.lca(a, b)
        charged = not index.terminal[ancestor] and ancestor in (a, b)
        return ancestor, (first, second), int(charged), int(charged)
    groups = {}
    for species, subtree in children:
        groups.setdefault(species, []).append(subtree)
    marks = sorted(groups)
    vertices = sorted(set(marks) | {index.lca(a, b) for a, b in zip(marks, marks[1:])})
    virtual_children = {v: [] for v in vertices}
    ancestors = []
    for v in vertices:
        while ancestors and not index.ancestor(ancestors[-1], v):
            ancestors.pop()
        if ancestors:
            virtual_children[ancestors[-1]].append(v)
        ancestors.append(v)
    forests = {}
    for v in reversed(vertices):
        local = groups.get(v, [])
        if index.terminal[v]:
            forests[v] = [join_all(local)]
            continue
        branches = virtual_children[v]
        if len(branches) == 2:
            first, second = (forests.pop(c) for c in branches)
            paired = [(first.pop(), second.pop()) for _ in range(min(len(first), len(second)))]
            existing = first if first else second
            existing.extend(paired)
        else:
            existing = forests.pop(branches[0]) if branches else []
        existing.extend(local)
        forests[v] = existing
    root = vertices[0]
    residual = forests.pop(root)
    maximum = 0 if index.terminal[root] else len(children)-1-int(root not in groups)
    return root, join_all(residual), len(residual)-1, maximum


def score_locus(index, gene_tree, sample_to_species):
    """Score one locus and construct a binary refinement of the same labelled leaves."""
    pending = [(gene_tree, False)]
    results = []
    seen = set()
    while pending:
        clade, ready = pending.pop()
        if isinstance(clade, str):
            if clade in seen:
                raise ValueError(f"repeated sample in one gene tree: {clade}")
            seen.add(clade)
            state = index.leaves[sample_to_species[clade]]
            results.append((state, clade, 0, 0))
        elif not isinstance(clade, (list, tuple)) or len(clade) < 2:
            raise ValueError("a gene-tree internal vertex needs at least two children")
        elif not ready:
            pending.append((clade, True))
            pending.extend((child, False) for child in reversed(clade))
        else:
            arity = len(clade)
            children = results[-arity:]
            del results[-arity:]
            mapped, witness, local_minimum, local_maximum = local_refinement(
                index, [(v, t) for v, t, _, _ in children]
            )
            minimum = local_minimum + sum(clade_min for _, _, clade_min, _ in children)
            maximum = local_maximum + sum(clade_max for _, _, _, clade_max in children)
            results.append((mapped, witness, minimum, maximum))
    _, witness, minimum, maximum = results.pop()
    return minimum, maximum, witness


def profile_score(profile):
    index = SpeciesIndex(profile["species_tree"])
    sample_to_species = profile["sample_to_species"]
    results = []
    total, upper_total = Fraction(), Fraction()
    for locus in profile["loci"]:
        weight = Fraction(str(locus.get("weight", 1)))
        if weight < 0:
            raise ValueError("locus weight must be nonnegative")
        score, maximum, witness = score_locus(index, locus["gene_tree"], sample_to_species)
        total += weight * score
        upper_total += weight * maximum
        results.append({"score": score, "maximum": maximum, "refinement": witness})
    return {"score": str(total), "maximum": str(upper_total), "loci": results}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=argparse.FileType())
    args = parser.parse_args()
    print(json.dumps(profile_score(json.load(args.profile)), indent=2))


if __name__ == "__main__":
    main()
