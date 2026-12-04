"""Check generator alignment against realized up-down path restrictions."""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from encoding import Generator, core_alignment, recover


def symmetric_core(r):
    width = 2 * r - 2
    edges = [(i, i + 1, False) for i in range(width - 1)]
    tails = (0, *range(r - 1))
    for i, tail in enumerate(tails):
        head = width + i
        edges.extend(((tail, head, True), (width - tail - 1, head, True)))
    return edges, {width + i: f"retic{i}" for i in range(r)}, set()


def core_with_parallel(r):
    edges = [(0, 1, True), (0, 1, True), (1, 2, True), (0, 2, True)]
    terminal = {2: "retic0"}
    next_vertex = 3
    for i in range(2, r):
        a, b, sink = range(next_vertex, next_vertex + 3)
        next_vertex += 3
        entrances = [u for u, v, d in edges if d and v == 2]
        for tail, vertex in zip(entrances, (a, b), strict=True):
            edges.remove((tail, 2, True))
            edges.extend(((tail, vertex, False), (vertex, 2, True), (vertex, sink, True)))
        terminal[sink] = f"retic{i-1}"
    return edges, terminal, {1}


def decorate(core, r, rng, dense):
    edges, terminal, must_fill = core(r)
    words = []
    for i in range(len(edges)):
        if dense or i in must_fill or rng.randrange(3) != 0:
            words.append(tuple(f"word{i:02d}-{j}" for j in range(rng.randrange(1, 4))))
        else:
            words.append(())
    return Generator(tuple(edges), terminal, tuple(words))


def permute(graph, rng):
    vertices = sorted({v for u, w, _ in graph.edges for v in (u, w)})
    rename = {v: i + 100 for i, v in enumerate(rng.sample(vertices, len(vertices)))}
    rows = []
    for (a, b, d), word in zip(graph.edges, graph.words, strict=True):
        if not d and rng.randrange(2):
            a, b, word = b, a, word[::-1]
        rows.append(((rename[a], rename[b], d), word))
    rng.shuffle(rows)
    edges, words = zip(*rows, strict=True)
    return Generator(edges, {rename[v]: x for v, x in graph.terminal.items()}, words)


def normalized(a, b, directed):
    if not directed and b < a:
        return b, a, directed
    return a, b, directed


def materialize(graph, universe):
    limit = max(max(a, b) for a, b, _ in graph.edges) + 1
    index = {x: limit + 2 * i for i, x in enumerate(sorted(universe))}
    edges = {normalized(v, index[x] + 1, False) for v, x in graph.terminal.items()}
    for (a, b, directed), word in zip(graph.edges, graph.words, strict=True):
        path = [a, *(index[x] for x in word), b]
        for left, right in zip(path, path[1:]):
            e = normalized(left, right, directed and right == b)
            assert e not in edges
            edges.add(e)
        edges.update((index[x], index[x] + 1, False) for x in word)
    return edges, {x: index[x] + 1 for x in graph.labels}


def adjacency(edges):
    adjacent = defaultdict(list)
    for a, b, d in edges:
        adjacent[a].append((b, 1 if d else 0, (a, b, d)))
        adjacent[b].append((a, -1 if d else 0, (a, b, d)))
    return adjacent


def path_union(edges, visible):
    adjacent = adjacency(edges)
    retained = set()
    for start, target in combinations(visible, 2):
        def visit(v, seen, moved_down, path):
            if v == target:
                retained.update(path)
            for w, direction, e in adjacent[v]:
                if w not in seen and not (moved_down and direction == -1):
                    visit(w, seen | {w}, moved_down or direction == 1, (*path, e))
        visit(start, {start}, False, ())
    while True:
        adjacent = adjacency(retained)
        contraction = next(((v, spokes) for v, spokes in adjacent.items()
                            if len(spokes) == 2 and v not in visible), None)
        if contraction is None:
            return retained
        _, ((a, da, first), (b, db, second)) = contraction
        retained.difference_update((first, second))
        assert not (da == db != 0)
        retained.add(normalized(a, b, True) if da == -1 or db == 1
                     else normalized(b, a, True) if db == -1 or da == 1
                     else normalized(a, b, False))


def verify_graph(graph, r, rng):
    markers = graph.markers()
    assert 3 <= len(markers) <= 5 * r - 2
    anchor = graph.restricted(markers)
    original_network, leaf_vertices = materialize(graph, graph.labels)
    missing = sorted(graph.labels - markers)
    sampled = [set(), *({x} for x in missing)]
    sampled.extend(map(set, rng.sample(list(combinations(missing, 2)),
                                       min(10, len(missing) * (len(missing) - 1) // 2))))
    for extra in sampled:
        known = markers | extra
        realized, _ = materialize(graph.restricted(known), graph.labels)
        assert path_union(original_network, {leaf_vertices[x] for x in known}) == realized
    rebuilt = recover(anchor, graph.labels, lambda x: permute(graph.restricted(x), rng))
    assert rebuilt.words == graph.words
    assert core_alignment(graph, permute(rebuilt, rng))
    return len(sampled), len(markers), len(graph.labels)


def main():
    rng = Random(624051)
    recorded = []
    fixture = None
    for core in (symmetric_core, core_with_parallel):
        for r in range(2, 8):
            for repetition in range(4):
                graph = decorate(core, r, rng, dense=repetition == 0)
                recorded.append((r, *verify_graph(graph, r, rng)))
                if core is symmetric_core and r == 4 and repetition == 0:
                    fixture = graph
    saved = Generator.load(json.loads((ROOT / "examples/level-four.json").read_text()))
    assert saved == fixture
    print(json.dumps({"realized_restrictions": sum(row[1] for row in recorded),
                      "generator_recoveries": len(recorded),
                      "maximum_level": max(row[0] for row in recorded),
                      "maximum_marker_set": max(row[2] for row in recorded),
                      "maximum_taxa": max(row[3] for row in recorded)}, indent=2))


if __name__ == "__main__":
    main()
