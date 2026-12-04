"""Audit the three-tree instance with the original CASS transition rules."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
TAXA = tuple(1 << index for index in range(8))
FULL = (1 << 8) - 1


def mask(labels):
    return sum(TAXA[value - 1] for value in labels)


def labels(clade):
    return tuple(i for i, bit in enumerate(TAXA, 1) if clade & bit)


def compatible(a, b):
    return a & b in (0, a, b)


def laminar(clusters):
    return all(compatible(a, b) for a, b in combinations(clusters, 2))


def subsets(blocks):
    return (sum(chosen) for k in range(1, len(blocks) + 1)
            for chosen in combinations(blocks, k))


def maximal_st_sets(clusters, blocks):
    possible = {block for block in subsets(blocks)
                if all(compatible(block, c) for c in clusters)
                and laminar({block & c for c in clusters})}
    return tuple(sorted(block for block in possible
                        if all(block == other or block & other != block for other in possible)))


def restrict(clusters, keep):
    return frozenset(c & keep for c in clusters if c & keep)


def collapse(clusters, blocks):
    groups = maximal_st_sets(clusters, blocks)
    quotiented = frozenset(c for c in clusters
                           if all(c == group or c & group != c for group in groups))
    return quotiented, groups


def incompatible_triple(clusters):
    return next((triple for triple in combinations(sorted(clusters), 3)
                 if all(not compatible(a, b) for a, b in combinations(triple, 2))), None)


@dataclass(frozen=True, slots=True)
class Network:
    size: int
    arcs: tuple[tuple[int, int], ...]
    leaves: tuple[tuple[int, int], ...]


def topology(net):
    parents = [[] for _ in range(net.size)]
    children = [[] for _ in range(net.size)]
    for u, v in net.arcs:
        children[u].append(v)
        parents[v].append(u)
    ready = [v for v, row in enumerate(parents) if not row]
    assert len(ready) == 1
    left = list(map(len, parents))
    for u in ready:
        for v in children[u]:
            left[v] -= 1
            if left[v] == 0:
                ready.append(v)
    assert len(ready) == net.size
    return parents, children, ready


def switching_sets(net):
    parents, children, ordered = topology(net)
    origins = dict(net.leaves)
    retics = [v for v in ordered if len(parents[v]) > 1]
    for keep in product(*(parents[v] for v in retics)):
        chosen = dict(zip(retics, keep))
        descendants = {}
        for u in reversed(ordered):
            clade = origins.get(u, 0)
            for v in children[u]:
                if chosen.get(v, u) == u:
                    clade |= descendants[v]
            descendants[u] = clade
        yield frozenset(descendants.values()) - {0}


def represents(net, requirement):
    pending = set(requirement)
    for clades in switching_sets(net):
        pending.difference_update(clades)
        if not pending:
            return True
    return False


def build_tree(clusters, blocks, artificial_root):
    if not blocks or not laminar(clusters):
        return None
    full = sum(blocks)
    clades = tuple(sorted(set(clusters) | set(blocks) | {full}))
    where = {clade: i for i, clade in enumerate(clades)}
    arcs = []
    for clade in clades:
        if clade != full:
            parent = min(c for c in clades if clade & c == clade and clade != c)
            arcs.append((where[parent], where[clade]))
    if artificial_root:
        arcs.append((len(clades), where[full]))
    return Network(len(clades) + artificial_root, tuple(arcs),
                   tuple((where[block], block) for block in blocks))


def expand(net, clusters, original, groups):
    arcs = list(net.arcs)
    leaves = []
    size = net.size
    for v, group in net.leaves:
        if group not in groups or group in original:
            leaves.append((v, group))
            continue
        local = tuple(b for b in original if b & group == b)
        tree = build_tree(restrict(clusters, group), local, False)
        assert tree is not None
        parentless = set(range(tree.size)) - {child for _, child in tree.arcs}
        root, = parentless
        rename = {root: v}
        for u in range(tree.size):
            if u != root:
                rename[u] = size
                size += 1
        arcs.extend((rename[u], rename[w]) for u, w in tree.arcs)
        leaves.extend((rename[u], block) for u, block in tree.leaves)
    return Network(size, tuple(arcs), tuple(leaves))


def hang(net, ix, jx, block):
    arcs = [arc for i, arc in enumerate(net.arcs) if i not in (ix, jx)]
    first, second, retic, leaf = range(net.size, net.size + 4)
    u, v = net.arcs[ix]
    s, t = net.arcs[jx]
    if ix == jx:
        arcs.extend(((u, first), (first, second), (second, v)))
    else:
        arcs.extend(((u, first), (first, v), (s, second), (second, t)))
    arcs.extend(((first, retic), (second, retic), (retic, leaf)))
    return Network(net.size + 4, tuple(arcs), (*net.leaves, (leaf, block)))


def branches(clusters, blocks):
    for removed in (*blocks, 0):
        keep = tuple(block for block in blocks if block != removed)
        before = restrict(clusters, sum(keep))
        if removed:
            after, groups = collapse(before, keep)
        else:
            after, groups = before, keep
        if groups:
            yield removed, before, keep, after, groups


def sequence_census(clusters, blocks, remaining):
    if remaining == 0:
        if laminar(clusters):
            yield ()
        return
    if remaining == 1 and incompatible_triple(clusters):
        return
    for removed, _, _, after, groups in branches(clusters, blocks):
        for tail in sequence_census(after, groups, remaining - 1):
            yield (labels(removed), *tail)


def replay_sequence(required, active, steps):
    if not steps:
        tree = build_tree(required, active, True)
        assert tree is not None
        return tree
    (removed, i, j), *tail = steps
    choice, = (step for step in branches(required, active) if step[0] == removed)
    removed, before, keep, after, groups = choice
    tree = replay_sequence(after, groups, tail)
    raw = hang(expand(tree, before, keep, groups), i, j, removed)
    assert represents(raw, required)
    return raw


def clean(net):
    arcs = set(net.arcs)
    active = set(range(net.size))
    named = {x: clade for x, clade in net.leaves if clade}
    while True:
        for v in sorted(active - named.keys()):
            incoming = {x for x, y in arcs if y == v}
            outgoing = {y for x, y in arcs if x == v}
            if not outgoing or (len(outgoing) == 1 and len(incoming) <= 1):
                arcs = {edge for edge in arcs if v not in edge}
                arcs |= {(a, b) for a in incoming for b in outgoing}
                active.remove(v)
                break
            if len(incoming) >= 2 and len(outgoing) == 1:
                child, = outgoing
                if sum(y == child for _, y in arcs) >= 2:
                    arcs = {(child if x == v else x, child if y == v else y)
                            for x, y in arcs if (x, y) != (v, child)}
                    active.remove(v)
                    break
        else:
            break
    dense = {v: index for index, v in enumerate(sorted(active))}
    return Network(len(dense), tuple(sorted((dense[u], dense[v]) for u, v in arcs)),
                   tuple(sorted((dense[v], m) for v, m in named.items())))


def enumerate_cass(clusters, blocks, budget):
    stats = Counter()

    @cache
    def solve(required, active, remaining):
        stats[remaining, "states"] += 1
        if remaining == 0:
            tree = build_tree(required, active, True)
            return () if tree is None else (tree,)
        if remaining == 1 and incompatible_triple(required):
            stats[remaining, "switching bound"] += 1
            return ()
        result = []
        for removed, before, keep, after, groups in branches(required, active):
            for subnetwork in solve(after, groups, remaining - 1):
                base = expand(subnetwork, before, keep, groups)
                for i, j in combinations_with_replacement(range(len(base.arcs)), 2):
                    stats[remaining, "attachment pairs"] += 1
                    child = hang(base, i, j, removed)
                    if represents(child, required):
                        result.append(child)
                        stats[remaining, "accepted"] += 1
        return tuple(result)

    return solve(clusters, blocks, budget), stats


def network_from_names(raw):
    vertices = sorted({v for edge in raw for v in edge}, key=repr)
    loc = {v: i for i, v in enumerate(vertices)}
    return Network(len(vertices), tuple((loc[u], loc[v]) for u, v in raw),
                   tuple((loc[v], TAXA[v - 1]) for v in vertices if isinstance(v, int)))


def separating(required):
    return all(any(not compatible(group, c) for c in required)
               for group in range(1, FULL) if group.bit_count() > 1)


def incompat_connected(required):
    attained = {next(iter(required))}
    while True:
        expanded = attained | {c for c in required if any(not compatible(c, a) for a in attained)}
        if expanded == attained:
            return expanded == required
        attained = expanded


def simple_level(net):
    parents, children, order = topology(net)
    reticulation_number = sum(max(0, len(p) - 1) for p in parents)
    root = order[0]
    leaves = dict(net.leaves)
    assert set(leaves.values()) == set(TAXA) and len(leaves) == len(TAXA)
    assert len(children[root]) == 2
    for v in order[1:]:
        assert (len(parents[v]), len(children[v])) in (
            {(1, 0)} if v in leaves else {(1, 2), (2, 1), (3, 1), (4, 1)})
    internal = set(range(net.size)) - set(leaves)
    assert len(internal) >= 3
    for removed in internal:
        available = internal - {removed}
        seen = {next(iter(available))}
        while seen != available:
            more = {v for w in seen for v in (*children[w], *parents[w]) if v in available}
            assert more - seen
            seen |= more
    return reticulation_number


def main():
    data = json.loads((HERE / "witness.json").read_text())
    required = frozenset(mask(cluster) for cluster in data["clusters"])
    distinct_trees = set()
    for bare in data["trees"]:
        profile = frozenset(mask(cluster) for cluster in bare)
        tree = build_tree(profile, TAXA, False)
        assert len(profile) == 6 and tree is not None and len(tree.arcs) == 14
        distinct_trees.add(profile)
    assert len(distinct_trees) == 3 and frozenset().union(*distinct_trees) == required
    assert separating(required) and incompat_connected(required)
    witness = network_from_names(data["edges"])
    assert simple_level(witness) == 3 and represents(witness, required)
    for taxon in TAXA:
        triple = incompatible_triple(restrict(required, FULL ^ taxon))
        assert triple is not None
        print("deletion obstruction", labels(taxon), tuple(map(labels, triple)))
    for budget in range(1, 4):
        outcomes, counts = enumerate_cass(required, TAXA, budget)
        assert not outcomes
        print("budget", budget, "raw outcomes", len(outcomes), "search", sorted(counts.items()))
    sequences = tuple(sequence_census(required, TAXA, 3))
    print("surviving downward sequences", sequences)
    trace = tuple((mask(removed), i, j) for removed, i, j in data["cass4_trace"])
    returned = clean(replay_sequence(required, TAXA, trace))
    assert simple_level(returned) == 4 and represents(returned, required)
    print("level-four CASS output validated")


if __name__ == "__main__":
    main()
