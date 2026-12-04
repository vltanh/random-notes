"""Compare shortest-path COOP realizations with interval cuts in their disk duals."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations
from pathlib import Path
import argparse
import json


@dataclass(frozen=True, slots=True)
class Embedding:
    edges: tuple
    rotations: tuple
    terminals: tuple

    def dart_source(self, dart):
        return self.edges[dart // 2][dart % 2]

    @property
    def bounded_faces(self):
        return len(self.edges) - len(self.rotations) + 1


@dataclass(frozen=True, slots=True)
class BoundaryDual:
    edges: tuple
    rotations: tuple
    gaps: tuple
    hidden: tuple


def face_walks(edges, rotations):
    """Face permutation of a rotation system with oriented, indexed darts."""
    order = {}
    for vertex, rotation in enumerate(rotations):
        if not rotation:
            raise ValueError("an embedded vertex is isolated")
        for index, dart in enumerate(rotation):
            if (dart in order or not 0 <= dart < 2 * len(edges)
                    or edges[dart // 2][dart % 2] != vertex):
                raise ValueError("rotation incidences do not match edge endpoints")
            order[dart] = rotation[(index + 1) % len(rotation)]
    if len(order) != 2 * len(edges):
        raise ValueError("rotation system is missing a dart")
    face_of = {}
    walks = []
    for dart in order:
        if dart in face_of:
            continue
        walk = []
        current = dart
        while current not in face_of:
            face_of[current] = len(walks)
            walk.append(current)
            current = order[current ^ 1]
        if current != dart:
            raise ValueError("invalid face permutation")
        walks.append(walk)
    return walks, face_of


def rotate_at(items, start):
    index = items.index(start)
    return items[index:] + items[:index]


def validate(coop):
    if len(set(coop.terminals)) != len(coop.terminals) or len(coop.terminals) < 3:
        raise ValueError("the disk construction requires at least three distinct leaves")
    if len(coop.rotations) <= max(coop.terminals) or min(coop.terminals) < 0:
        raise ValueError("terminal index is outside the rotation system")
    if any(not darts or ((len(darts) == 1) != (vertex in coop.terminals))
           for vertex, darts in enumerate(coop.rotations)):
        raise ValueError("the taxa must be exactly the graph's leaves")
    if any(weight < 0 for _, _, weight in coop.edges):
        raise ValueError("provide nonnegative rational edge lengths")
    walks, _ = face_walks(coop.edges, coop.rotations)
    if len(distances(coop.edges, coop.terminals[0])) != len(coop.rotations):
        raise ValueError("the graph is disconnected")
    if len(walks) != coop.bounded_faces + 1:
        raise ValueError("rotation system does not describe a plane graph")
    for walk in walks:
        leaves = tuple(coop.dart_source(dart) for dart in walk
                       if coop.dart_source(dart) in coop.terminals)
        if len(leaves) == len(coop.terminals):
            order = rotate_at(leaves, coop.terminals[0])
            if order == coop.terminals or rotate_at(order[::-1], order[0]) == coop.terminals:
                return
    raise ValueError("the specified leaf order is not present on a face")


def add_boundary(edges, rotations, terminals, inner_faces):
    """Insert a boundary cycle through the specified corners of the terminals."""
    original_count = len(edges)
    n = len(terminals)
    boundary = tuple(zip(terminals, terminals[1:] + terminals[:1], (Fraction(0),) * n))
    augmented = edges + boundary
    for reverse in (False, True):
        extended = list(rotations)
        for i, terminal in enumerate(terminals):
            forward = 2 * (original_count + i)
            backward = (2 * (original_count + (i - 1) % n)) ^ 1
            original = rotations[terminal]
            extended[terminal] = ((forward, *original, backward) if reverse else
                                  (backward, *original, forward))
        walks, face = face_walks(augmented, extended)
        if len(walks) != inner_faces + 1:
            continue
        outer_sides = [(2 * (original_count + i)) ^ int(not reverse) for i in range(n)]
        outer_ids = {face[dart] for dart in outer_sides}
        if len(outer_ids) != 1:
            continue
        outer, = outer_ids
        return walks, face, outer, tuple(dart ^ 1 for dart in outer_sides)
    raise ValueError("could not place the cycle around the input embedding")


def disk_dual(coop):
    validate(coop)
    walks, face, outer, inner_sides = add_boundary(
        coop.edges, coop.rotations, coop.terminals, coop.bounded_faces + len(coop.terminals))
    boundary_faces = tuple(face[dart] for dart in inner_sides)
    if len(set(boundary_faces)) != len(coop.terminals):
        raise ValueError("a gap face contains more than one boundary edge")
    old_faces = sorted(f for f in range(len(walks)) if f != outer)
    number = {f: i for i, f in enumerate(old_faces)}
    corner = dict(zip(boundary_faces, inner_sides))
    rotations = []
    for f in old_faces:
        walk = walks[f]
        if f in corner:
            walk = rotate_at(walk, corner[f])[1:]
        rotations.append(tuple(walk))
    edges = tuple((number[face[2 * i]], number[face[2 * i + 1]], weight)
                  for i, (_, _, weight) in enumerate(coop.edges))
    gaps = tuple(number[f] for f in boundary_faces)
    hidden = tuple(v for v in range(len(old_faces)) if v not in gaps)
    return BoundaryDual(edges, tuple(rotations), gaps, hidden)


def reverse_dual(dual):
    """Return the interior-face dual with zero-length labelled pendant stubs."""
    size = len(dual.edges) - len(dual.hidden) + 1
    walks, face, outer, inner_sides = add_boundary(dual.edges, dual.rotations, dual.gaps, size)
    inner = {f: i for i, f in enumerate(f for f in range(len(walks)) if f != outer)}
    edges = tuple((inner[face[2 * i]], inner[face[2 * i + 1]], weight)
                  for i, (_, _, weight) in enumerate(dual.edges))
    taxa = tuple(range(size, size + len(dual.gaps)))
    attachments = tuple((taxon, inner[face[inner_sides[i - 1]]], Fraction(0))
                        for i, taxon in enumerate(taxa))
    return edges + attachments, taxa


def distances(edges, source):
    neighbors = {}
    for u, v, weight in edges:
        neighbors.setdefault(u, []).append((v, weight))
        neighbors.setdefault(v, []).append((u, weight))
    result = {}
    queue = [(Fraction(0), source)]
    while queue:
        value, vertex = heappop(queue)
        if vertex in result:
            continue
        result[vertex] = value
        for neighbor, weight in neighbors[vertex]:
            if neighbor not in result:
                heappush(queue, (value + weight, neighbor))
    return result


def cut_cost(edges, source_side):
    return sum(weight for u, v, weight in edges if (u in source_side) != (v in source_side))


def optimal_interval_cuts(dual, start, finish):
    """Enumerative oracle that returns every optimum for a small hidden set."""
    boundary = frozenset(dual.gaps[start:finish])
    best, choices = None, []
    for n in range(len(dual.hidden) + 1):
        for selected in combinations(dual.hidden, n):
            cost = cut_cost(dual.edges, boundary.union(selected))
            if best is None or cost < best:
                best, choices = cost, [frozenset(selected)]
            elif cost == best:
                choices.append(frozenset(selected))
    return best, choices


def minimum_interval_cut(dual, start, finish):
    """Exact augmenting-path min cut and its smallest source side."""
    source, sink = len(dual.rotations), len(dual.rotations) + 1
    residual = [{} for _ in range(sink + 1)]

    def add(u, v, weight):
        if u != v:
            residual[u][v] = residual[u].get(v, Fraction(0)) + weight
            residual[v].setdefault(u, Fraction(0))

    for u, v, weight in dual.edges:
        add(u, v, weight)
        add(v, u, weight)
    too_large = 1 + sum(weight for _, _, weight in dual.edges)
    for i, gap in enumerate(dual.gaps):
        if start <= i < finish:
            add(source, gap, too_large)
        else:
            add(gap, sink, too_large)

    flow = Fraction(0)
    while True:
        queue = deque([source])
        parents = {source: source}
        while queue and sink not in parents:
            prior = queue.popleft()
            for following, remaining in residual[prior].items():
                if remaining > 0 and following not in parents:
                    parents[following] = prior
                    queue.append(following)
        if sink not in parents:
            return flow, frozenset(dual.hidden).intersection(parents)
        path = []
        child = sink
        while child != source:
            parent = parents[child]
            path.append((parent, child))
            child = parent
        change = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= change
            residual[v][u] += change
        flow += change


def interval_matrix(coop):
    dual = disk_dual(coop)
    n = len(dual.gaps)
    return dual, {(i, j): minimum_interval_cut(dual, i, j)[0]
                  for i, j in combinations(range(n), 2)}


def load(data):
    return Embedding(tuple((a, b, Fraction(cost)) for a, b, cost in data["edges"]),
                     tuple(map(tuple, data["rotations"])), tuple(data["terminals"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("embedding", type=Path)
    args = parser.parse_args()
    coop = load(json.loads(args.embedding.read_text()))
    dual, values = interval_matrix(coop)
    rows = [[str(values.get((min(i, j), max(i, j)), 0))
             for j in range(len(dual.gaps))] for i in range(len(dual.gaps))]
    print(json.dumps({"bounded_faces": len(dual.hidden), "matrix": rows}, indent=2))


if __name__ == "__main__":
    main()
