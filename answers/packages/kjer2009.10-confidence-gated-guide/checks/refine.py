"""Confidence-gated guide refinement from a trusted core and guide-specific ensembles."""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path


def leaves(tree):
    if isinstance(tree, str):
        return [tree]
    if not isinstance(tree, (list, tuple)) or len(tree) != 2:
        raise ValueError("A guide tree must be a taxon name or a nested binary pair")
    return leaves(tree[0]) + leaves(tree[1])


def alignment(raw, taxa):
    if raw.keys() != set(taxa):
        raise ValueError("Every alignment must name the same taxa")
    rows = tuple(raw[t] for t in taxa)
    if not rows[0] or len({len(x) for x in rows}) != 1:
        raise ValueError("Alignment rows must be nonempty and have matching lengths")
    if any(not c.isascii() or (c != "-" and not c.isalpha()) for row in rows for c in row):
        raise ValueError("Alignments must contain ASCII letters and gap symbols '-'")
    rows = tuple(row.upper() for row in rows)
    positions = [0] * len(taxa)
    indexed = []
    for letters in zip(*rows):
        label = []
        for i, char in enumerate(letters):
            label.append(None if char == "-" else positions[i])
            positions[i] += char != "-"
        if all(item is None for item in label):
            raise ValueError("All-gap columns do not encode any indexed residue")
        indexed.append((tuple(label), letters))
    ungapped = tuple(row.replace("-", "") for row in rows)
    return ungapped, tuple(indexed)


def fitch(tree, observed, alphabet):
    if isinstance(tree, str):
        symbol = observed[tree]
        return (alphabet if symbol == "-" else frozenset((symbol,))), 0
    left, left_cost = fitch(tree[0], observed, alphabet)
    right, right_cost = fitch(tree[1], observed, alphabet)
    shared = left & right
    if shared:
        return shared, left_cost + right_cost
    return left | right, left_cost + right_cost + 1


def column_score(tree, taxa, letters):
    alphabet = frozenset(letters) - {"-"}
    return fitch(tree, dict(zip(taxa, letters)), alphabet)[1]


@dataclass(frozen=True)
class Evidence:
    confidence: Fraction
    probabilities: tuple[Fraction, ...]
    scores: dict[str, tuple[int, ...]]


def collect_ensemble(taxa, trees, spec):
    ungapped, base = alignment(spec["base"], taxa)
    supports = Counter()
    masks = []
    for raw in spec["alternatives"]:
        profile, columns = alignment(raw, taxa)
        if profile != ungapped:
            raise ValueError("Alternatives must align the same ungapped sequences")
        mask = frozenset(label for label, _ in columns)
        masks.append(mask)
        supports.update(mask)
    if not masks:
        raise ValueError("Supply at least one weighted-by-count alternative")
    probabilities = tuple(Fraction(supports[label], len(masks)) for label, _ in base)
    # The untrimmed base is always admissible. A replicated alternative counts
    # multiple times for confidence and only once for possible retained columns.
    base_labels = frozenset(label for label, _ in base)
    projected = [base_labels]
    seen = {base_labels}
    for mask in masks:
        kept = mask & base_labels
        if kept not in seen:
            projected.append(kept)
            seen.add(kept)
    scores = {}
    for name, tree in trees.items():
        per_column = [(label, column_score(tree, taxa, letters)) for label, letters in base]
        scores[name] = tuple(sum(score for label, score in per_column if label in kept)
                             for kept in projected)
    return ungapped, Evidence(min(probabilities), probabilities, scores)


def robust_margin(current, challenger, matrices):
    return sum(min(a - b for a, b in zip(m[current], m[challenger])) for m in matrices)


def refine(taxa, trees, core, blocks, thresholds):
    if len(taxa) < 3 or len(taxa) != len(set(taxa)) or not trees:
        raise ValueError("Require at least three distinct taxa and one candidate tree")
    if any(sorted(leaves(tree)) != sorted(taxa) for tree in trees.values()):
        raise ValueError("Each candidate tree must contain every taxon exactly once")
    if (not thresholds or not all(0 < t <= 1 for t in thresholds)
            or any(a < b for a, b in zip(thresholds, thresholds[1:]))):
        raise ValueError("Confidence thresholds must be nonincreasing in (0, 1]")
    _, core_columns = alignment(core, taxa)
    start = {name: (sum(column_score(tree, taxa, c) for _, c in core_columns),)
             for name, tree in trees.items()}

    versions = {}
    for block, supplied in blocks.items():
        if supplied.keys() != trees.keys():
            raise ValueError("Supply an ensemble for every guide in each block")
        profiles = []
        versions[block] = {}
        for name, spec in supplied.items():
            profile, evidence = collect_ensemble(taxa, trees, spec)
            profiles.append(profile)
            versions[block][name] = evidence
        if any(x != profiles[0] for x in profiles[1:]):
            raise ValueError("Guide versions of a block must align the same ungapped sequences")
    candidates = tuple(sorted(trees))
    current = min(candidates, key=lambda name: start[name][0])
    initial = current
    admitted = {}
    changes = []
    for threshold in thresholds:
        while True:
            added = []
            for block in sorted(blocks):
                evidence = versions[block][current]
                if block not in admitted and evidence.confidence >= threshold:
                    admitted[block] = (current, evidence)
                    added.append(block)
            margins = {}
            matrices = [start, *(evidence.scores for _, evidence in admitted.values())]
            for challenger in candidates:
                if challenger != current:
                    margins[challenger] = robust_margin(current, challenger, matrices)
            best = max(margins, key=margins.__getitem__, default=None)
            move = best is not None and margins[best] > 0
            if added or move:
                changes.append({"threshold": str(threshold), "guide": current, "admitted": added,
                                "next_guide": best if move else current, "margins": margins})
            if move:
                current = best
            elif not added:
                break
    return {
        "initial_guide": initial, "guide": current, "changes": changes,
        "final_margins": margins,
        "admitted": {block: {"guide": name,
                              "min_confidence": str(evidence.confidence),
                              "column_confidence": [str(q) for q in evidence.probabilities]}
                     for block, (name, evidence) in admitted.items()},
        "unadmitted": sorted(blocks.keys() - admitted.keys()),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON guides, aligned core and per-guide ensembles")
    args = parser.parse_args()
    d = json.loads(args.input.read_text())
    result = refine(d["taxa"], d["trees"], d["core"], d["blocks"],
                    tuple(Fraction(str(t)) for t in d["thresholds"]))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
