"""Check quartet counts, pooled-information failure and the native consumer."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from conflict import bits, canonical, incident_groups, nontrivial, quartet_counts, split_profile
from native import summarize


@cache
def rooted_sets(taxa):
    """All rooted binary hierarchies, represented by their non-root clades."""
    if len(taxa) == 1:
        return (frozenset(),)
    anchor, *rest = taxa
    out = []
    for k in range(len(rest)):
        for tail in combinations(rest, k):
            left = (anchor, *tail)
            right = tuple(t for t in rest if t not in tail)
            for a, b in product(rooted_sets(left), rooted_sets(right)):
                out.append(a | b | {sum(left), sum(right)})
    return tuple(out)


def unrooted(n):
    mask = (1 << n) - 1
    return mask, [(tree | {1}) for tree in rooted_sets(tuple(bits(mask ^ 1)))]


def project(edges, present):
    return {canonical(s & present, present) for s in edges
            if nontrivial(s & present, present)}


def brute(present, edges, groups):
    counts = [0, 0, 0, 0]
    for a, b, c, d in product(*(tuple(bits(present & g)) for g in groups)):
        all4 = a | b | c | d
        splits = project(edges, all4)
        matches = [i for i, side in enumerate((a | b, a | c, a | d))
                   if canonical(side, all4) in splits]
        assert len(matches) <= 1
        index = matches[0] if matches else 3
        counts[index] += 1
    return tuple(counts)


def exhaustive(results):
    for n in (4, 5, 6, 7):
        full, trees = unrooted(n)
        assert len(trees) == {4: 3, 5: 15, 6: 105, 7: 945}[n]
        cases = trees if n <= 6 else trees[::19]
        for ref in cases:
            for side in project(ref, full):
                groups = incident_groups(ref, side, full)
                for i, gene in enumerate(cases):
                    if n == 7 and i % 7:
                        continue
                    # A second gene view drops a leaf where enough taxa remain.
                    masks = (full, full ^ (1 << (i % n))) if n >= 5 else (full,)
                    for present in masks:
                        projected = project(ref, present)
                        internal = project(gene, present)
                        if not all(present & group for group in groups):
                            assert split_profile(present, projected, projected-internal,
                                                 internal-projected, groups) is None
                            results["nondecisive_loci"] += 1
                            continue
                        # Compare the binary tree and a contracted gene tree.
                        variants = (internal, internal - {min(internal)})
                        for actual in variants:
                            missing, extra = projected - actual, actual - projected
                            assert len(extra) - len(missing) == len(actual) - len(projected)
                            expected = brute(present, actual, groups)
                            assert quartet_counts(present, extra, groups)[1:3] == expected[1:3]
                            whole, computed = split_profile(present, projected, missing,
                                                            extra, groups)
                            assert computed == expected
                            for count, match in zip(computed, whole):
                                assert match == int(count == sum(expected))
                            results["exact_profiles"] += 1


LEFT = (((0, 1), (2, 3)), ((0, 2), (1, 4)), ((1, 3), (2, 4)))
RIGHT = (((0, 1), (2, 4)), ((0, 2), (1, 3)), ((1, 4), (2, 3)))
FULL = 31
REF = ((0, 1), (3, 4))
AXIS_GROUPS = (3, 4, 8, 16)


def mask(pair):
    return sum(1 << leaf for leaf in pair)


def check_witness(results):
    actual = [{canonical(mask(side), FULL) for side in pair}
              for pair in (*LEFT, *RIGHT)]
    projected = {canonical(mask(side), FULL) for side in REF}
    assert [g & projected for g in actual[:3]] == [g & projected for g in actual[3:]]
    assert Counter(s for g in actual[:3] for s in g) == Counter(s for g in actual[3:] for s in g)
    profiles = [brute(FULL, gene, AXIS_GROUPS) for gene in actual]
    settings = tuple(tuple(sum(row[i] for row in p) for i in range(4))
                     for p in (profiles[:3], profiles[3:]))
    assert settings == ((1, 2, 3, 0), (1, 3, 2, 0))
    results["pooled_histogram_counterexamples"] += 1


def as_newick(pair):
    outsider = next(leaf for leaf in range(5) if all(leaf not in s for s in pair))
    cherries = (f"({a},{b})" for a, b in pair)
    return f"({','.join(cherries)},{outsider});"


def native_check(binary, scratch):
    with TemporaryDirectory(dir=scratch, prefix="split-conflict.") as temp:
        folder = Path(temp)
        ref = folder / "ref.nwk"
        ref.write_text(as_newick(REF) + "\n")
        paths = []
        for key, ensemble in (("left", LEFT), ("right", RIGHT)):
            genes = folder / f"{key}.tsv"
            rows = [f"g{i}\t{as_newick(pair)}" for i, pair in enumerate(ensemble)]
            # An unresolved and an incomplete gene exercise coverage/no-conflict.
            rows += ["star\t(0,1,2,3,4);", "missing\t(0,2,3,4);"]
            genes.write_text("\n".join(rows) + "\n")
            for scope in ("support", "full"):
                output = folder / f"{key}-{scope}"
                run([str(binary), "--reference", str(ref), "--genes", str(genes),
                     "--scope", scope, "--out", str(output)], check=True, capture_output=True)
                context = json.loads((output / "context.json").read_text())
                axis = next(row["id"] for row in context["axes"] if int(row["split_hex"], 16) == 7)
                paths.append(summarize(output, axis))
        one, one_full, two, two_full = paths
        assert one == one_full and two == two_full
        assert one["incompatible_split_histogram"] == two["incompatible_split_histogram"]
        assert one["whole_split_counts"] == two["whole_split_counts"]
        assert list(one["quartet_counts"].values()) == [1, 2, 3, 3]
        assert list(two["quartet_counts"].values()) == [1, 3, 2, 3]
        return len(paths)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path)
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    if args.native and (args.scratch is None or not args.scratch.is_dir()):
        parser.error("--native needs an existing --scratch directory")
    results = Counter()
    check_witness(results)
    exhaustive(results)
    if args.native:
        results["pinned_native_diagnostics"] = native_check(args.native.resolve(), args.scratch)
    print(json.dumps(results, indent=2, sort_keys=True))
