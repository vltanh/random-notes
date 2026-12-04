"""Compare local split ledgers with exhaustive global switchings."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from network import Network, canonical, mask


def root_graph(edges, start):
    adjacency = defaultdict(list)
    for arc, (a, b) in edges:
        adjacency[a].append((b, arc))
        adjacency[b].append((a, arc))
    parent = {start: None}
    order = [start]
    for u in order:
        for v, arc in adjacency[u]:
            if v not in parent:
                parent[v] = u, arc
                order.append(v)
    return order, parent


def full_bridge_groups(network):
    groups = defaultdict(list)
    for index, _ in enumerate(network.arcs):
        others = [(i, edge) for i, edge in enumerate(network.arcs) if i != index]
        reached, _ = root_graph(others, network.root)
        a, b = network.arcs[index]
        if a in reached and b in reached:
            continue
        names = [label for node, label in network.leaves.items() if node in reached]
        key = canonical(mask(names, network.bits), network.full)
        groups[key].append(index)
    return {key: tuple(arc_ids) for key, arc_ids in groups.items()}


def summarize_global(network, coverage, selected_splits, candidates, groups):
    visible_taxa = mask(coverage, network.bits)
    projected = {canonical(mask(side, network.bits), visible_taxa) for side in selected_splits}
    all_arc_ids = set(range(len(network.arcs)))
    retic_arcs = {i for c in candidates for i in c}
    unit_bridge_ids = {i for members in groups.values() for i in members}
    primitive = sorted((*groups.values(), *((i,) for i in all_arc_ids - unit_bridge_ids)))
    coordinate = {ids: Counter() for ids in primitive}
    split_state = []
    rf, p_g = Counter(), Fraction(0)
    for parents in product(*candidates):
        weight = Fraction(1)
        for arc in parents:
            weight *= network.probability[arc]
        if not weight:
            continue
        excluded = retic_arcs - set(parents)
        edges = [(i, edge) for i, edge in enumerate(network.arcs) if i not in excluded]
        order, parent = root_graph(edges, network.root)
        counts = {v: network.bits.get(network.leaves.get(v), 0) & visible_taxa for v in order}
        projected_arc = {}
        for u in reversed(order[1:]):
            v, arc = parent[u]
            key = canonical(counts[u], visible_taxa)
            if not key:
                projected_arc[arc] = "structural"
            elif min(key.bit_count(), (visible_taxa ^ key).bit_count()) == 1:
                projected_arc[arc] = "trivial"
            else:
                projected_arc[arc] = key
            counts[v] |= counts[u]
        current = {ids: projected_arc.get(ids[0], "inactive") for ids in primitive}
        assert all(all(projected_arc.get(i, "inactive") == s for i in ids)
                   for ids,s in current.items())
        distinct = Counter(s for s in current.values() if isinstance(s, int))
        for ids, s in current.items():
            if isinstance(s, str):
                coordinate[ids][s] += weight
            else:
                status = "mapped" if s in projected else "discordant"
                coordinate[ids][status if distinct[s] == 1 else "fused_" + status] += weight
        rf[len(distinct.keys() ^ projected)] += weight
        p_g += weight * int(distinct.keys() == projected)
        split_state.append((weight, distinct))

    all_splits = set().union(*(state for _, state in split_state))
    hist = {s: Counter() for s in all_splits}
    for weight, state in split_state:
        for s in all_splits:
            hist[s][state[s]] += weight
    return coordinate, hist, rf, p_g


def generated(rng, nretics):
    arcs = [("r", "a"), ("r", "b")]
    leaves = {"a": "a", "b": "b"}
    for step in range(nretics):
        a, old = arcs.pop(rng.randrange(len(arcs)))
        split, u, v, retic, left, right = [f"p{step}{x}" for x in "suvhlr"]
        arcs += [(a, split), (split, u), (split, v), (u, left),
                 (u, retic), (v, right), (v, retic), (retic, old)]
        leaves.update({left: left, right: right})
    incoming = defaultdict(list)
    for i, (a, b) in enumerate(arcs):
        incoming[b].append(i)
    candidates = [indices for indices in incoming.values() if len(indices) == 2]
    probabilities = {}
    for c in candidates:
        tau = Fraction(rng.randrange(0, 6), 5)
        left, right = [arcs[i] for i in c]
        probabilities[left[1]] = {left[0]: str(tau), right[0]: str(1-tau)}
    return Network("r", arcs, leaves, probabilities), candidates


def checks():
    rng = Random(93)
    counts = Counter()
    for nretics in range(6):
        for _ in range(18):
            network, choices = generated(rng, nretics)
            groups = full_bridge_groups(network)
            assert groups == network.bridge_groups
            for __ in range(18):
                coverage = rng.sample(tuple(network.bits), rng.randrange(2, len(network.bits)+1))
                labels = rng.sample(coverage, len(coverage))
                column = [labels[:i] for i in range(2, len(labels)-1)]
                true = summarize_global(network, coverage, column, choices, groups)
                coords, hist, rf, display = network.ledger(coverage, column)
                assert dict(coords) == true[0]
                assert hist == true[1]
                assert rf == true[2] and display == true[3]
                assert sum(rf.values()) == 1 and min(rf.keys()) >= 0
                counts["mask_profiles"] += 1
                counts["distinct_split_marginals"] += len(hist)
                counts["coordinate_state_profiles"] += len(coords)
                counts["global_assignments_compared"] += 2 ** nretics
    crosses_the_bridge(counts)
    return counts


def crosses_the_bridge(counts):
    base = Path(__file__).resolve().parents[1] / "examples"
    network = Network(**json.loads((base / "two-galls.json").read_text()))
    gene = json.loads((base / "four-taxon-gene.json").read_text())
    _, hist, rf, exact = network.ledger(gene["taxa"], gene["splits"])
    assert len(hist) == 1
    occupancy = next(iter(hist.values()))
    assert dict(occupancy) == {2: Fraction(1, 4), 3: Fraction(1, 2), 4: Fraction(1, 4)}
    assert exact == 1 and rf == {0: 1}
    counts["explicit_cross_blob_fusions"] += 1


def native(binary, scratch):
    arcs = [("r", "x"), ("r", "y"), ("x", "A"), ("x", "B"), ("y", "C"),
            ("y", "z"), ("z", "D"), ("z", "w"), ("w", "E"), ("w", "F")]
    graph = Network("r", arcs, {x:x for x in "ABCDEF"})
    genes = [("((A,B),(D,(E,F)));", [["A","B"],["E","F"]]),
             ("((A,D),(B,(E,F)));", [["A","D"],["E","F"]])]
    with TemporaryDirectory(dir=scratch, prefix="network-splitaligner.") as temp:
        folder = Path(temp)
        (folder/"ref.nwk").write_text("((A,B),(C,(D,(E,F))));\n")
        (folder/"genes.tsv").write_text("\n".join(f"g{i}\t{t}" for i,(t,_) in enumerate(genes))+"\n")
        run([str(binary), "--reference", "ref.nwk", "--genes", "genes.tsv", "--scope", "full",
             "--out", "out"], cwd=folder, check=True, capture_output=True, text=True)
        records = [json.loads(line) for line in (folder/"out/composites.jsonl").read_text().splitlines()]
        fused = [row for row in records if row["group_state"] in ("Mapped", "NA_fuse_topo")]
        assert [row["group_state"] for row in fused] == ["Mapped", "NA_fuse_topo"]
        states = [dict(graph.ledger("ABDEF", emitted)[0]) for _, emitted in genes]
        for outcome, expected in zip(states, ("fused_mapped", "fused_discordant")):
            assert outcome[graph.bridge_groups[3]][expected] == 1
            assert outcome[graph.bridge_groups[7]][expected] == 1
    return 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-splitaligner", type=Path)
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    if args.native_splitaligner and (args.scratch is None or not args.scratch.is_dir()):
        parser.error("native run needs an existing --scratch directory")
    results = checks()
    if args.native_splitaligner:
        results["pinned_native_tree_examples"] = native(args.native_splitaligner.resolve(), args.scratch)
    print(json.dumps(results, indent=2, sort_keys=True))
