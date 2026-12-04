"""Enumerate sparse relation fibres and verify exact DAG witnesses."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from regularization import Observation, sparse_rows


def data_relation(observation, relation):
    return [(observation.labels(p), observation.labels(q)) for p, q in relation]


def descendants(graph):
    children = {node: set() for node in graph["vertices"]}
    for top, bottom in graph["edges"]:
        children[top].add(bottom)
    assert {node for node, below in children.items() if not below} == set(graph["leaf_labels"])

    desc = {}

    def follow(v):
        if v not in desc:
            below = set().union(*(follow(w) for w in children[v]))
            desc[v] = {v} | below
        return desc[v]

    return {v: follow(v) for v in graph["vertices"]}


def literal_lca_system(observation, graph):
    """Compute unique pair LCAs using reachability, independently of masks."""
    desc = descendants(graph)
    leaf_ids = {bit: node for node, leaf in graph["leaf_labels"].items()
                for bit in (observation.bits[leaf],)}
    pair_lca = {}
    for pair in observation.pairs:
        required = {node for bit, node in leaf_ids.items() if pair & bit}
        common = {v for v, below in desc.items() if required <= below}
        lowest = [v for v in common if not (desc[v] & (common - {v}))]
        if len(lowest) == 1:
            pair_lca[pair] = lowest[0]
    masks = {p: sum(bit for bit, leaf in leaf_ids.items() if leaf in desc[v])
             for p, v in pair_lca.items()}
    comparisons = {(p, q) for p, plca in pair_lca.items() for q, qlca in pair_lca.items()
                   if (p & q).bit_count() == 1 and plca in desc[qlca]}
    return masks, comparisons


def brute_fibres(n):
    """Exhaust every subset of defined pairs and every possible LCA mask."""
    leaves = tuple("abcd"[:n])
    observation = Observation(leaves, [])
    options = [tuple([None] + [chosen for chosen in range(1 << n) if chosen & p == p])
               for p in observation.pairs]
    fibres = defaultdict(set)
    closed = 0
    for candidate in product(*options):
        selected = {key: value for key, value in zip(observation.pairs, candidate, strict=True)
                    if value is not None}
        if any(p & target == p and source & target != source
               for p, source in selected.items() for target in selected.values()):
            continue
        closed += 1
        relation = frozenset((p, q) for p, own in selected.items()
                             for q, above in selected.items()
                             if (p & q).bit_count() == 1 and own & above == own)
        fibres[relation].add(frozenset(set(observation.bits.values()) | set(selected.values())))

    counts = Counter()
    for relation, possible in fibres.items():
        data = Observation(leaves, data_relation(observation, relation))
        least = data.least()
        alternatives = list(data.alternatives(least))
        if len(possible) == 1:
            assert not alternatives
            counts["unique_fibres"] += 1
            if len(least) != len(observation.pairs):
                counts["unique_fibres_with_undefined_pairs"] += 1
        else:
            assert alternatives
            counts["ambiguous_fibres"] += 1
        for rows in [least] + [other for _, other in alternatives]:
            literal, sparse = literal_lca_system(data, data.realize(rows))
            assert literal == rows and sparse == relation
            assert data.cluster_family(rows) in possible
            counts["exhaustive_fibre_witnesses"] += 1
        assert all(data.cluster_family(other) != data.cluster_family(least)
                   for _, other in alternatives)
        canonical = data.reg2(least)
        positions = descendants(canonical)
        masks = {sum(data.bits[leaf] for v, leaf in canonical["leaf_labels"].items() if v in below)
                 for below in positions.values()}
        assert masks == data.cluster_family(least)
        for upper, lower in canonical["edges"]:
            assert not any(lower in positions[between] for between in positions[upper] - {lower, upper})
        counts["hasse_reconstructions"] += 1
    counts["closed_cluster_tables"] = closed
    counts["exhaustive_fibres"] = len(fibres)

    if n == 3:
        possible_sparse = [(p, q) for p in observation.pairs for q in observation.pairs if p != q]
        for k in range(len(possible_sparse) + 1):
            for subset in combinations(possible_sparse, k):
                current = Observation(leaves, data_relation(observation, subset))
                state = current.analyze()["status"]
                assert (state != "inconsistent") == (frozenset(subset) in fibres)
                counts["three_leaf_sparse_inputs"] += 1
    return counts


def arbitrary_dags():
    rng = random.Random(202699)
    counts = Counter()
    for num_leaves in range(2, 9):
        for _ in range(100):
            names = tuple(f"L{i}" for i in range(num_leaves))
            observation = Observation(names, [])
            num_vertices = num_leaves + rng.randint(0, 9)
            edges = []
            for parent in range(num_leaves, num_vertices):
                children = [child for child in range(parent) if rng.random() < 0.25]
                if not children:
                    children = [rng.randrange(parent)]
                edges.extend((parent, child) for child in children)
            graph = {"vertices": list(range(num_vertices)), "edges": edges,
                     "leaf_labels": dict(enumerate(names))}
            actual, relations = literal_lca_system(observation, graph)
            data = Observation(names, data_relation(observation, relations))
            least = data.least()
            assert sparse_rows(least) == relations
            assert all(initial & actual[p] == initial for p, initial in least.items())
            variants = list(data.alternatives(least))
            if not variants:
                assert data.cluster_family(actual) == data.cluster_family(least)
                assert actual == least
                counts["unique_random_fibres"] += 1
            for rows in [least] + ([variants[0][1]] if variants else []):
                realized, extracted = literal_lca_system(data, data.realize(rows, rooted=True))
                assert realized == rows and extracted == relations
                counts["rooted_witnesses"] += 1
            counts["random_dags"] += 1
    return counts


def fixtures():
    root = Path(__file__).resolve().parents[1] / "examples"
    unique = json.loads((root / "unique-undefined.json").read_text())
    first = Observation(unique["leaves"], unique["comparisons"])
    assert first.analyze()["status"] == "unique"
    assert first.pair_mask(("b", "c")) not in first.least()

    ambiguous = json.loads((root / "ambiguous-membership.json").read_text())
    second = Observation(ambiguous["leaves"], ambiguous["comparisons"])
    base = second.least()
    variants = list(second.alternatives(base))
    assert {witness[0] for witness, _ in variants} == {"membership"}
    expansion = next(rows for witness, rows in variants
                     if witness == ("membership", second.pair_mask(("b", "c")), second.bits["a"]))
    assert set(expansion) == set(base)
    assert second.cluster_family(expansion) != second.cluster_family(base)


if __name__ == "__main__":
    fixtures()
    counts = Counter()
    for leaves in (2, 3, 4):
        counts.update(brute_fibres(leaves))
    counts.update(arbitrary_dags())
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
