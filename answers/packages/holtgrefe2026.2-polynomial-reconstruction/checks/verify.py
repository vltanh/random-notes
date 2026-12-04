"""Synthetic exact queries for distinct blob types, nesting, and gluing."""

from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from reconstruct import (Network, Query, components_and_links, edge, neighbors, reconstruct_from_blob_tree,
                         reconstruct_simple)


def ladder(level, prefix):
    """One simple blob with a pair of backbone paths and a reticulation per rung."""
    p = list(range(level))
    q = list(range(level, 2 * level))
    r = list(range(2 * level, 3 * level))
    links = {edge(p[0], q[0])}
    leaves = {}
    for i in range(level):
        links.update((edge(p[i], r[i], True), edge(q[i], r[i], True)))
        if i:
            links.update((edge(p[i - 1], p[i]), edge(q[i - 1], q[i])))
        leaf = 3 * level + i
        leaves[f"{prefix}r{i}"] = leaf
        links.add(edge(r[i], leaf))
    for i, end in enumerate((p[-1], q[-1])):
        leaf = 4 * level + i
        leaves[f"{prefix}a{i}"] = leaf
        links.add(edge(end, leaf))
    return Network(leaves, frozenset(links))


def parallel_side(prefix):
    """A level-two blob whose generator has parallel reticulation arcs."""
    leaves = {f"{prefix}a": 5, f"{prefix}b": 6, f"{prefix}c": 7}
    links = ((0, 1, False), (0, 2, False), (0, 3, True), (2, 3, True), (3, 4, True),
             (1, 4, True), (1, 5, False), (2, 6, False), (4, 7, False))
    return Network(leaves, frozenset(edge(a, b, directed) for a, b, directed in links))


def random_extensions(start, count, rng, prefix):
    net = start
    for i in range(count):
        eligible = [e for e in sorted(net.edges) if all(v not in net.leaves.values() for v in e[:2])]
        net = net.insert(rng.choice(eligible), f"{prefix}{i:02d}")
    return net


def join_blobs(first, first_port, second, second_port):
    n = max(max(a, b) for a, b, _ in first.edges) + 1
    outer_edge = tuple(e for e in first.edges if first.leaves[first_port] in e[:2])
    inner_edge = tuple(e for e in second.edges if second.leaves[second_port] in e[:2])
    assert len(outer_edge) == len(inner_edge) == 1
    a = next(x for x in outer_edge[0][:2] if x != first.leaves[first_port])
    b = next(x for x in inner_edge[0][:2] if x != second.leaves[second_port])
    edges = first.edges - set(outer_edge)
    edges |= {edge(x + n, y + n, d) for x, y, d in second.edges - set(inner_edge)}
    edges |= {edge(a, b + n)}
    leaves = {k: v for k, v in first.leaves.items() if k != first_port}
    leaves.update({k: v + n for k, v in second.leaves.items() if k != second_port})
    return Network(leaves, frozenset(edges))


def given_blob_tree(network):
    groups, links = components_and_links(network.edges)
    part = {v: i for i, (group, _) in enumerate(groups) for v in group}
    return Network({x: part[v] for x, v in network.leaves.items()},
                   frozenset(edge(part[u], part[v]) for u, v, _ in links))


def stress_simple(rng):
    cases = []
    nesting = 0
    for level, constructor in ((2, lambda prefix: ladder(2, prefix)), (2, parallel_side),
                               (3, lambda prefix: ladder(3, prefix))):
        for trial in range(6):
            net = random_extensions(constructor("t"), 3 + trial % 3, rng, "x")
            K = level + 2
            query = Query(net.leaves, K, net.restricted)
            result = reconstruct_simple(net.leaves, query, K)
            assert result.signature() == net.signature()
            assert result.reticulation_count() == net.reticulation_count() == level
            for _ in range(8):
                outer = rng.sample(sorted(net.leaves), K)
                inner = rng.sample(outer, 3)
                direct = net.restricted(inner)
                nested = net.restricted(outer).restricted(inner)
                assert direct.signature() == nested.signature()
                nesting += 1
            actual = len(query.cache)
            assert actual <= comb(len(net.leaves), 3) + len(net.leaves) ** 2
            cases.append((len(net.leaves), actual, query.simulations))
    return cases, nesting


def stress_joined(rng):
    results = []
    for level in (2, 3):
        for trial in range(4):
            first = random_extensions(ladder(level, "l"), 3 + trial % 2, rng, "x")
            second = random_extensions(parallel_side("r"), 4, rng, "y")
            source = join_blobs(first, "la0", second, "ra")
            blob_tree = given_blob_tree(source)
            query = Query(source.leaves, level + 2, source.restricted)
            recovered = reconstruct_from_blob_tree(blob_tree, query, level + 2)
            assert recovered.signature() == source.signature()
            results.append((len(source.leaves), len(query.cache), query.simulations))
            if level == 3 and trial == 0:
                fixture = {"level": level, "source": source.dump(), "blob_tree": blob_tree.dump()}
                saved = json.loads((ROOT / "examples/two-blobs.json").read_text())
                assert all(Network.load(fixture[key]).signature() == Network.load(saved[key]).signature()
                           for key in ("source", "blob_tree"))
    return results



def check_parallel_suppression():
    links = {(0, 1, False), (0, 2, False), (0, 3, False), (3, 4, False),
             (3, 5, True), (4, 5, True), (4, 6, False), (5, 7, False)}
    network = Network({"a": 1, "b": 2, "omitted": 6, "c": 7}, frozenset(links))
    reduced = network.restricted(("a", "b", "c"))
    expected = Network({"a": 1, "b": 2, "c": 7},
                       frozenset({edge(0, 1), edge(0, 2), edge(0, 7)}))
    assert reduced.signature() == expected.signature()
    return 1


if __name__ == "__main__":
    rng = Random(51831)
    simple, nesting = stress_simple(rng)
    joined = stress_joined(rng)
    print(json.dumps({"simple_reconstructions": len(simple), "joined_reconstructions": len(joined),
                      "nested_restriction_checks": nesting,
                      "parallel_suppression_regression": check_parallel_suppression(),
                      "largest_query_run": max(simple + joined, key=lambda row: row[1])},
                     indent=2, sort_keys=True))
