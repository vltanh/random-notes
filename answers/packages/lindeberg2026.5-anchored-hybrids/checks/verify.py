"""Independent LCA, hybrid and block checks on synthetic DAGs."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from anchored import anchored_network


def subsets(values):
    values = tuple(values)
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def descendant_matrix(vertices, arcs):
    below = {(p, q) for p, q in arcs} | {(v, v) for v in vertices}
    for m in vertices:
        pred = {p for p, q in below if q == m}
        succ = {q for p, q in below if p == m}
        below.update((p, q) for p in pred for q in succ)
    return below


def block_hybrid_counts(vertices, arcs):
    incoming = Counter(q for _, q in arcs)
    hybrids = {v for v, degree in incoming.items() if degree > 1}
    neighbors = {v: set() for v in vertices}
    for a, b in arcs:
        neighbors[a].add(b)
        neighbors[b].add(a)
    positions, unfinished, sizes = {}, [], []

    def dfs(v, parent):
        positions[v] = len(positions)
        low = positions[v]
        for w in sorted(neighbors[v]):
            if w == parent:
                continue
            if w in positions:
                if positions[w] < positions[v]:
                    unfinished.append((v, w))
                    low = min(low, positions[w])
            else:
                unfinished.append((v, w))
                subtree_low = dfs(w, v)
                low = min(low, subtree_low)
                if subtree_low >= positions[v]:
                    block = set()
                    while unfinished:
                        edge = unfinished.pop()
                        block.update(edge)
                        if edge == (v, w):
                            break
                    sizes.append(len(block & hybrids))
        return low

    for v in vertices:
        if v not in positions:
            dfs(v, None)
    return len(hybrids), max(sizes, default=0)


def check_constructed(parents, leaf_rows, stats):
    result = anchored_network(parents, leaf_rows)
    arcs = result["edges"]
    vertices = sorted({v for edge in arcs for v in edge})
    below = descendant_matrix(vertices, arcs)
    graph_leaves = set(vertices) - {p for p, _ in arcs}
    assert graph_leaves == set(result["leaves"])
    assert all((result["root"], q) in below for q in vertices)
    lca_cache = {}
    for edge in result["strict_lca_relation"]:
        for label in edge:
            if label in lca_cache:
                continue
            common = {a for a in vertices if all((a, x) in below for x in label)}
            lowest = {a for a in common if not any(b != a and (a, b) in below for b in common)}
            assert len(lowest) == 1
            lca_cache[label] = next(iter(lowest))
        left, right = (lca_cache[label] for label in edge)
        assert (right, left) in below and left != right
        stats["raw_strict_comparisons_checked"] += 1

    for leaf, entries in leaf_rows.items():
        assert {i for i in parents if (("row", i), ("leaf", leaf)) in below} == set(entries)
    total, level = block_hybrid_counts(vertices, arcs)
    assert total == result["minimum_hybrid_vertices"]
    if result["minimum_maximum_block_hybrids"] is not None:
        assert level == result["minimum_maximum_block_hybrids"]
        stats["antichain_block_instances"] += 1
    stats["constructed_instances"] += 1


def lower_bounds(vertices, rows, arcs, stats):
    below = descendant_matrix(vertices, arcs)
    leaves = set(vertices) - {a for a, _ in arcs}
    members = {v: frozenset(i for i in rows if (i, v) in below) for v in vertices}
    multis = set()
    for x in leaves:
        signature = members[x]
        if not signature or signature in (members[i] for i in rows):
            continue
        multis.add(signature)
        possible = [v for v in vertices if members[v] == signature and (v, x) in below]
        highest = next(v for v in possible
                       if not any(u != v and (u, v) in below for u in possible))
        parents = [u for u, v in arcs if v == highest]
        assert len(parents) > 1 and set().union(*(members[u] for u in parents)) == signature
        stats["highest_hybrid_witnesses"] += 1
    total = sum(value > 1 for value in Counter(v for _, v in arcs).values())
    assert total >= len(multis)
    stats["arbitrary_dag_global_bounds"] += 1

    if any(i != j and (i, j) in below for i in rows for j in rows):
        return
    if len(set(vertices) - {q for _, q in arcs}) != 1:
        return
    components = [{i} for i in rows]
    for signature in multis:
        covered = [group for group in components if group & signature]
        components = [group for group in components if not group & signature]
        components.append(set().union(*covered))
    demand = max((sum(signature <= group for signature in multis) for group in components),
                 default=0)
    assert block_hybrid_counts(vertices, arcs)[1] >= demand
    stats["arbitrary_network_block_bounds"] += 1


if __name__ == "__main__":
    stats = Counter()
    fixtures = sorted((Path(__file__).resolve().parents[1] / "examples").glob("*.json"))
    for source in fixtures:
        spec = json.loads(source.read_text())
        check_constructed(spec["parents"], spec["leaf_rows"], stats)
    rng = random.Random(260505)
    for trial in range(160):
        rows = tuple("ABCDEF"[:rng.randint(1, 6)])
        parents = {i: None if trial % 2 else rng.choice([None, *rows[:j]])
                   for j, i in enumerate(rows)}
        signatures = []
        for minimal in subsets(rows):
            closed = set(minimal)
            for i in reversed(rows):
                if i in closed and parents[i] is not None:
                    closed.add(parents[i])
            signatures.append(closed)
        leaf_rows = {str(i): rng.choice(signatures) for i in range(rng.randint(0, 8))}
        check_constructed(parents, leaf_rows, stats)

    small = tuple(range(6))
    for arcs in subsets(combinations(small, 2)):
        lower_bounds(small, (1, 2, 3), arcs, stats)
    larger = tuple(range(11))
    possible = list(combinations(larger, 2))
    for _ in range(200):
        arcs = [edge for edge in possible if rng.random() < 0.18]
        lower_bounds(larger, (1, 3, 5, 7), arcs, stats)
    print(json.dumps(dict(stats), indent=2, sort_keys=True))
