"""Independent set, leaf-quartet and exact constrained optimization checks."""

from collections import Counter
from functools import cache
from itertools import combinations, product
import argparse
import json
from pathlib import Path
from random import Random
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from infer import optimize
from tagged import PackedGene, parse


def index(raw):
    kids, labels, _ = raw
    parent = {child: u for u, pair in enumerate(kids) for child in pair}
    ancestors = {}
    for u in range(len(kids)):
        ancestors[u] = (u, *ancestors[parent[u]]) if u in parent else (u,)
    return parent, ancestors


def lca(nodes, paths):
    first, *rest = nodes
    return next(u for u in paths[first] if all(u in paths[leaf] for leaf in rest))


def topology(quartet, paths, labels):
    def distance(u, v):
        return len(paths[u]) + len(paths[v]) - 2 * len(paths[lca((u, v), paths)])

    a, *others = quartet
    partitions = [(distance(a, b) + distance(c, d), ((labels[a], labels[b]), (labels[c], labels[d])))
                  for i, b in enumerate(others)
                  for c, d in [(others[(i + 1) % 3], others[(i + 2) % 3])]]
    _, paired = min(partitions)
    return frozenset(frozenset(pair) for pair in paired)


def classes(raw):
    kids, labels, tags = raw
    leaf_ids = [i for i, label in enumerate(labels) if label is not None]
    parent, ancestors = index(raw)
    answer = {}
    for quartet in combinations(leaf_ids, 4):
        species = frozenset(labels[q] for q in quartet)
        if len(species) != 4:
            continue
        if any(tags[lca(triple, ancestors)] == "D" for triple in combinations(quartet, 3)):
            continue
        overall = lca(quartet, ancestors)
        used_edges = {(parent[u], u) for leaf in quartet for u in ancestors[leaf]
                      if len(ancestors[u]) > len(ancestors[overall])}
        degree = Counter(v for edge in used_edges for v in edge)
        anchors = tuple(v for v, d in degree.items() if d == 3)
        assert len(anchors) == 2
        key = species, lca(anchors, ancestors)
        split = topology(quartet, ancestors, labels)
        if key in answer:
            assert answer[key] == split
        answer[key] = split
    return answer


def brute_score(species_raw, gene_classes):
    _, labels, _ = species_raw
    _, ancestors = index(species_raw)
    ids = {label: i for i, label in enumerate(labels) if label is not None}
    return sum(topology(tuple(ids[label] for label in sorted(species)), ancestors, labels) == shape
               for dictionary in gene_classes for (species, _), shape in dictionary.items())


@cache
def resolutions(taxa):
    if len(taxa) == 1:
        return taxa
    anchor, *rest = taxa
    return tuple(f"({left},{right})"
                 for k in range(len(rest))
                 for tail in combinations(rest, k)
                 for left, right in product(resolutions((anchor, *tail)),
                                            resolutions(tuple(x for x in rest if x not in tail))))


def sets(raw):
    children, labels, _ = raw
    inside = [set() for _ in children]
    for u in range(len(children) - 1, -1, -1):
        if children[u]:
            a, b = children[u]
            inside[u] = inside[a] | inside[b]
        else:
            inside[u] = {labels[u]}
    return inside


def compiled_score(species_raw, packed):
    taxa = sets(species_raw)
    result = 0
    for kids, names in zip(species_raw[0], taxa):
        if not kids:
            continue
        a, b = kids
        partition = (taxa[a], taxa[b], taxa[0] - names)
        colors = {label: i for i, group in enumerate(partition) for label in group}
        result += sum(gene.weight(colors) for gene in packed)
    return result


def check_intersections(raw, gene, colors, tally):
    children, labels, tags = raw
    inside = sets(raw)
    _, ancestors = index(raw)
    for node, left, right, exterior in gene.intersections(colors):
        a, b = children[node]
        reachable = {label for leaf, label in enumerate(labels) if label is not None and
                     node not in ancestors[leaf] and tags[lca((node, leaf), ancestors)] == "S"}
        for set_of_names, counter in zip((inside[a], inside[b], reachable), (left, right, exterior)):
            assert counter == tuple(sum(colors[label] == i for label in set_of_names)
                                    for i in range(3))
            tally["intersection_rows"] += 1


def random_tree(leaves, rng):
    if len(leaves) == 1:
        return leaves[0]
    split = rng.randrange(1, len(leaves))
    a, b = leaves[:split], leaves[split:]
    tag = "D" if (set(a) & set(b) or rng.randrange(6) == 0) else ""
    return f"({random_tree(a, rng)},{random_tree(b, rng)}){tag}"


def run_exact():
    rng = Random(436)
    taxa = tuple("ABCDE")
    species_trees = [parse(f"(A,{rest})", tagged=False) for rest in resolutions(taxa[1:])]
    all_clusters = [subset for k in range(2, len(taxa)) for subset in combinations(taxa, k)]
    results = Counter()
    template = "((((A,A)D,B),(C,D)),((A,C),(B,D)))D;"
    raw = parse(template)
    compiled = PackedGene(*raw)
    assert len(compiled.species) == 4 and len(classes(raw)) == 2
    for tree in species_trees:
        assert compiled_score(tree, [compiled]) == brute_score(tree, [classes(raw)])
        results["score_comparisons"] += 1
    for _ in range(240):
        packed, ground = [], []
        for family_id in range(3):
            # The first family contains all species; the other loci can lack some of them.
            leaves = list(taxa) if family_id == 0 else rng.sample(taxa, rng.randrange(3, 6))
            leaves.extend(rng.choices(leaves, k=rng.randrange(0, 6)))
            rng.shuffle(leaves)
            raw = parse(random_tree(leaves, rng))
            gene = PackedGene(*raw)
            check_intersections(raw, gene, {name: rng.randrange(3) for name in taxa}, results)
            packed.append(gene)
            ground.append(classes(raw))

        best = 0
        for species in species_trees:
            expected = brute_score(species, ground)
            assert compiled_score(species, packed) == expected
            best = max(best, expected)
            results["score_comparisons"] += 1
        score, best_tree = optimize(packed, all_clusters)
        assert score == best == brute_score(parse(best_tree, tagged=False), ground)
        results["optimization_cases"] += 1
        expected_clusters = [["B", "C"], ["D", "E"], ["B", "C", "D", "E"]]
        expected = parse("(A,((B,C),(D,E)));", tagged=False)
        value, chosen = optimize(packed, expected_clusters)
        assert value == brute_score(expected, ground)
        assert value == brute_score(parse(chosen, tagged=False), ground)
        results["restricted_cases"] += 1
    subset = ("((A,B),(C,D));", "((((A,A)D,B),(C,D)),((A,B),(C,D)))D;")
    raw_families = [parse(family) for family in subset]
    known = list(map(classes, raw_families))
    score, tree = optimize([PackedGene(*family) for family in raw_families], [], True)
    assert score == sum(len(ground) for ground in known) == brute_score(
        parse(tree, tagged=False), known)
    results["complete_seed_cases"] += 1
    try:
        PackedGene(*parse("((A,A),B);"))
    except ValueError:
        results["invalid_tag_rejections"] += 1
    else:
        raise AssertionError("overlapping speciation tag should fail")
    return results


def check_native(binary, scratch):
    with TemporaryDirectory(dir=scratch, prefix="aster-tagged.") as temp:
        folder = Path(temp)
        source, mapping, exported = (folder / n for n in ("genes.nwk", "labels.tsv", "tagged.nwk"))
        source.write_text("((((a1,a2),b),(c,d)),((a3,c2),(b2,d2)));\n((a1,b),(c,d));\n")
        mapping.write_text("a1\tA\na2\tA\na3\tA\nb\tB\nb2\tB\nc\tC\nc2\tC\nd\tD\nd2\tD\n")
        run([str(binary), "-i", str(source), "-a", str(mapping), "-o", str(exported), "-T"],
            check=True, capture_output=True)
        lookup = dict(row.split("\t") for row in mapping.read_text().splitlines())
        raw = [parse(row, lookup) for row in exported.read_text().splitlines() if row.strip()]
        packed = [PackedGene(*parsed) for parsed in raw]
        gene_classes = list(map(classes, raw))
        expected = {compiled_score(parse(species, tagged=False), packed)
                    for species in ("((A,B),(C,D));", "((A,C),(B,D));", "((A,D),(B,C));")}
        score, tree = optimize(packed, [q for k in (2, 3) for q in combinations("ABCD", k)])
        assert score == max(expected) == brute_score(parse(tree, tagged=False), gene_classes)
        return len(packed)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-aster", type=Path)
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    if args.native_aster and (args.scratch is None or not args.scratch.is_dir()):
        parser.error("--native-aster needs an existing --scratch directory")
    result = run_exact()
    if args.native_aster:
        result["native_tagged_families"] = check_native(args.native_aster.resolve(), args.scratch)
    print(json.dumps(result, sort_keys=True, indent=2))
