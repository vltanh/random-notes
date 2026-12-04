"""Report alternative support for an internal axis in free SplitAligner Fast output."""

import argparse
from collections import Counter
import csv
from fractions import Fraction
from itertools import groupby
import json
from pathlib import Path

from conflict import QUARTETS, canonical, incident_groups, incompatible, nontrivial, split_profile


def jsonl(path):
    with path.open() as stream:
        for line in stream:
            yield json.loads(line)


def normalized(text, mask):
    split = int(text, 16)
    if not 0 < split < mask or split & mask != split:
        raise ValueError("invalid split for the gene's coverage")
    return canonical(split, mask)


def gene_rows(folder, coverage):
    events = groupby(jsonl(folder / "unmatched.jsonl"), key=lambda x: x["gene_idx"])
    event = next(events, None)
    with (folder / "genes.tsv").open(newline="") as stream:
        for pos, row in enumerate(csv.DictReader(stream, delimiter="\t")):
            if int(row["gene_idx"]) != pos or row["status"] != "OK":
                raise ValueError("expected a complete native gene index")
            cov = row["coverage_id"]
            present, reference = coverage[cov]
            unmapped, absent = set(), set()
            if event is not None and event[0] == pos:
                for entry in event[1]:
                    if entry["gene_id"] != row["gene_id"] or entry["coverage_id"] != cov:
                        raise ValueError("unmatched ledger disagrees with gene index")
                    split = normalized(entry["split_hex"], present)
                    if entry["direction"] == "gene_unmatched":
                        target = unmapped
                    elif entry["direction"] == "reference_absent":
                        target = absent
                    else:
                        raise ValueError("unexpected unmatched direction")
                    if nontrivial(split, present):
                        target.add(split)
                event = next(events, None)
            if event is not None and event[0] <= pos:
                raise ValueError("unmatched ledger has out-of-order records")
            if absent - reference or unmapped & reference:
                raise ValueError("unmatched ledger conflicts with reference projections")
            yield present, reference, absent, unmapped
    if event is not None:
        raise ValueError("unmatched ledger has records outside the gene index")


def summarize(folder, axis_id):
    manifest = json.loads((folder / "manifest.json").read_text())
    if (manifest["status"] != "COMPLETED" or manifest["role"] != "free" or
            manifest["scope"] not in ("support", "full") or
            not manifest["unmatched_splits"]["written"]):
        raise ValueError("use complete free full/support output with unmatched export enabled")
    context = json.loads((folder / "context.json").read_text())
    taxa = context["taxa"]
    whole_mask = (1 << len(taxa)) - 1
    axes = {row["id"]: int(row["split_hex"], 16) for row in context["axes"]}
    center = axes[axis_id]
    if not nontrivial(center, whole_mask):
        raise ValueError("choose an internal axis")
    groups = incident_groups(axes.values(), center, whole_mask)

    def names(mask):
        return [name for i, name in enumerate(taxa) if mask & (1 << i)]

    coverage = {}
    for row in jsonl(folder / "coverage.jsonl"):
        present = int(row["mask_hex"], 16)
        projected = {int(projection["split_hex"], 16) for projection in row["projections"]
                     if min(projection["side_count"], projection["other_count"]) >= 2}
        coverage[row["coverage_id"]] = (present, {normalized(hex(x), present) for x in projected})

    whole = Counter()
    quartet = Counter()
    equal_locus = Counter()
    hist = Counter()
    decisive = 0
    seen = 0
    for present, reference, absent, unmapped in gene_rows(folder, coverage):
        seen += 1
        result = split_profile(present, reference, absent, unmapped, groups)
        if result is None:
            continue
        decisive += 1
        whole_counts, quartet_counts = result
        whole.update(dict(zip((*QUARTETS, "other"), (*whole_counts, 1 - sum(whole_counts)))))
        per_locus = dict(zip((*QUARTETS, "unresolved"), quartet_counts))
        quartet.update(per_locus)
        equal_locus.update({q: Fraction(count, sum(quartet_counts))
                            for q, count in per_locus.items()})
        for split in unmapped:
            if incompatible(split, center & present, present):
                hist[present, split] += 1
    if seen != manifest["gene_count"]:
        raise ValueError("manifest disagrees with the number of gene rows")

    return {
        "axis": axis_id,
        "groups": {color: names(mask) for color, mask in zip("ABCD", groups)},
        "n_genes": seen,
        "decisive_genes": decisive,
        "whole_split_counts": {q: whole[q] for q in (*QUARTETS, "other")},
        "quartet_counts": {q: quartet[q] for q in (*QUARTETS, "unresolved")},
        "quartet_fractions_equal_locus": ({q: str(equal_locus[q] / decisive)
                                           for q in (*QUARTETS, "unresolved")}
                                          if decisive else None),
        "incompatible_split_histogram": [
            {"coverage": names(mask), "side": names(split), "count": count}
            for (mask, split), count in sorted(hist.items())
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--axis", type=int, required=True)
    args = parser.parse_args()
    try:
        result = summarize(args.folder, args.axis)
    except (OSError, ValueError, KeyError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
