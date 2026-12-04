"""Check indexed joins, incremental search and an all-incomplete fixture."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from infer import edge_regions, expand, leaves, parse
from panels import pair_candidates
from search import ClusterSearch


def exact_join(a, left, b, right):
    overlap = a & b
    answer = {}
    for (x, p), (y, q) in product(left.items(), right.items()):
        for xside, yside in product((x, a ^ x), (y, b ^ y)):
            shared = xside & overlap
            if shared == (yside & overlap) and shared not in (0, overlap):
                if shared & (overlap & -overlap):
                    answer[xside | yside] = p * q
    return answer


def random_splits(mask, rng):
    cuts = [side for side in range(1, mask) if side & mask == side and side < mask ^ side]
    rng.shuffle(cuts)
    return {side: rng.randrange(1, 9) for side in cuts[:rng.randrange(len(cuts) + 1)]}


def verify_joins(results):
    rng = Random(267)
    for n in range(4, 9):
        full = (1 << n) - 1
        for _ in range(240):
            a = rng.randrange(1, full)
            b = (full ^ a) | (a & rng.randrange(full))
            x, y = random_splits(a, rng), random_splits(b, rng)
            direct = exact_join(a, x, b, y)
            indexed = list(pair_candidates(x, a, y, b, full))
            assert len(indexed) == len(direct) and dict(indexed) == direct
            assert dict(pair_candidates(x, a, y, b, full, ranked=False)) == direct
            assert [score for _, score in indexed] == sorted(direct.values(), reverse=True)
            results["indexed_pair_cases"] += 1
            results["compatible_proposals"] += len(indexed)
    for private in (4, 8, 16, 32):
        left = [1 << i for i in range(2, private + 2)]
        right = [leaf << private for leaf in left]
        a, b = sum(left) | 3, sum(right) | 3

        def chain(bits):
            inside = 1
            sides = {}
            for j, leaf in enumerate(bits[:-1], start=1):
                inside |= leaf
                sides[inside] = j
            return sides

        glued = dict(pair_candidates(chain(left), a, chain(right), b, a | b))
        assert len(glued) == (private - 1) ** 2
        results["quadratic_output_families"] += 1


def full_search(clusters, full, weight):
    scores = {}
    graph = {}
    for parent in sorted(clusters, key=lambda c: (c.bit_count(), c)):
        if parent.bit_count() == 1:
            scores[parent] = 0
            continue
        alts = set()
        for a in clusters:
            b = a ^ parent
            if a < b and a < parent and a & parent == a and b in clusters:
                alts.add((a, b))
        graph[parent] = alts
        values = [scores[a] + scores[b] + weight(tuple(sorted((a, b, full ^ parent))))
                  for a, b in alts if a in scores and b in scores]
        if values:
            scores[parent] = max(values)
    return scores, graph


def verify_updates(results):
    rng = Random(812)
    for n in range(4, 9):
        full = (1 << n) - 1
        for _ in range(45):
            calls = Counter()

            def weights(parts):
                return (parts[0] * 11 + parts[1] * 13 + parts[2] * 17) % 283

            def observed(parts):
                calls[parts] += 1
                return weights(parts)

            change = [i for i in range(1, full)
                      if i.bit_count() > 1 and rng.randrange(3) == 0]
            rng.shuffle(change)
            result = ClusterSearch(full, observed)
            for start in range(0, len(change), 5):
                result.optimize_batch(change[start:start + 5])
                expected, graph = full_search(result.clusters, full, weights)
                assert result.scores == expected
                assert all(result.graph.get(c, set()) == options for c, options in graph.items())
                assert all(f == 1 for f in calls.values())
                results["incremental_batches"] += 1
            results["unique_weight_evaluations"] += len(calls)


def prune(tree, included):
    if isinstance(tree, str):
        return tree if tree in included else None
    nodes = tuple(x for child in tree if (x := prune(child, included)) is not None)
    return nodes[0] if len(nodes) == 1 else nodes or None


@cache
def rooted(taxa):
    if len(taxa) == 1:
        return taxa
    a, *rest = taxa
    return tuple((x, y) for size in range(len(rest)) for tail in combinations(rest, size)
                 for x, y in product(rooted((a, *tail)),
                                     rooted(tuple(t for t in rest if t not in tail))))


def check_limit(results):
    # These projections agree on both overlap sides but need not come
    # from the same edge of a complete witness tree.
    ids = {taxon: 1 << i for i, taxon in enumerate("abcdef")}
    t = rooted(tuple("bcdef"))
    a = sum(ids[x] for x in "abcd")
    b = sum(ids[x] for x in "abef")
    x = ids["a"] | ids["c"]
    y = ids["a"] | ids["e"]
    c = x | y
    assert dict(pair_candidates({x: 1}, a, {y: 1}, b, a | b)) == {c: 1}
    for subtree in t:
        tree = ("a", subtree)
        mask, complete, _ = edge_regions(tree, ids)
        _, left, _ = edge_regions(prune(tree, "abcd"), ids)
        _, right, _ = edge_regions(prune(tree, "abef"), ids)
        if min(x, a ^ x) in left and min(y, b ^ y) in right and min(c, mask ^ c) not in complete:
            results["nonimplication_witness"] = str(tree)
            return
    raise AssertionError("expected a witness")


def incomplete_fixture():
    truth = parse("(((a,(b,c)),(d,e)),((f,(g,h)),(i,j)));")
    baseline = parse("(((a,(b,c)),(f,(g,h))),((d,e),(i,j)));")
    panels = ("abefgh", "bcdghij")
    taxa = tuple(sorted(leaves(truth)))
    genes = [prune(truth, panel) for panel in panels]
    genes.extend(prune(truth, q) for q in combinations(taxa, 4))
    return truth, baseline, taxa, genes


def check_missing(results):
    truth, baseline, taxa, genes = incomplete_fixture()
    ids = {t: 1 << i for i, t in enumerate(taxa)}
    full, true_splits, _ = edge_regions(truth, ids)
    central = sum(ids[t] for t in "abcde")
    assert all(mask != full and mask & central != central and mask & (full ^ central) != full ^ central
               for mask, _, _ in (edge_regions(g, ids) for g in genes))
    result = expand(genes, baseline)
    present, recovered, _ = edge_regions(parse(result["species_tree"]), ids)
    assert present == full and recovered == true_splits
    ceiling = sum(len(tuple(combinations(leaves(tree), 4))) for tree in genes)
    assert result["initial_quartet_agreement"] < result["quartet_agreement"] == ceiling
    results["all_incomplete_loci"] = len(genes)
    results["incomplete_score_before"] = result["initial_quartet_agreement"]
    results["incomplete_score_after"] = result["quartet_agreement"]


def directly_score(genes, tree):
    value = 0
    for gene in genes:
        for q in combinations(sorted(leaves(gene)), 4):
            ids = {name: 1 << i for i, name in enumerate(q)}
            gene_split = edge_regions(prune(gene, q), ids)[1]
            species_split = edge_regions(prune(tree, q), ids)[1]
            value += gene_split == species_split
    return value


def native_replay(binary, scratch):
    def render(tree):
        if isinstance(tree, str):
            return tree
        return "(" + ",".join(render(child) for child in tree) + ")"

    _, _, _, genes = incomplete_fixture()
    with TemporaryDirectory(dir=scratch, prefix="astral-panel.") as temp:
        folder = Path(temp)
        data = folder / "genes.nwk"
        saved = folder / "native.nwk"
        data.write_text("".join(render(gene) + ";\n" for gene in genes))
        common = [str(binary), "-i", str(data), "--cpu", "--threads", "1"]
        out = run([*common, "-o", str(saved), "--search-space", "S1"], cwd=folder,
                  check=True, capture_output=True, text=True)
        assert "Final quartet score = 132" in out.stderr + out.stdout
        seed = parse(saved.read_text())
        off = run([*common, "-o", str(folder / "unanchored.nwk"), "--search-space", "S1",
                   "--no-anchor-outgroup"], cwd=folder, capture_output=True, text=True)
        assert off.returncode != 0
        assert "Cannot recover either child membership" in off.stderr + off.stdout
        for method in ("I1", "I2", "I3", "I4"):
            score = run([*common, "--score-species-tree", str(saved),
                         "--intersection-method", method], cwd=folder,
                        check=True, capture_output=True, text=True)
            assert "QUARTET_SCORE: 168" in score.stdout
        expanded = expand(genes, seed)
        assert expanded["initial_quartet_agreement"] == directly_score(genes, seed) == 168
        assert expanded["quartet_agreement"] == directly_score(genes, parse(expanded["species_tree"])) == 245
        return {
            "native_inference_printed": 132,
            "native_saved_tree_exact": 168,
            "native_score_only_methods": 4,
            "unanchored_traceback_failures": 1,
            "expanded_native_seed_exact": 245,
        }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-astralx", type=Path)
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    if args.native_astralx and (args.scratch is None or not args.scratch.is_dir()):
        parser.error("--native-astralx needs an existing --scratch directory")
    outcome = Counter()
    verify_joins(outcome)
    verify_updates(outcome)
    check_limit(outcome)
    check_missing(outcome)
    if args.native_astralx:
        outcome.update(native_replay(args.native_astralx.resolve(), args.scratch))
    print(json.dumps(outcome, sort_keys=True, indent=2))
