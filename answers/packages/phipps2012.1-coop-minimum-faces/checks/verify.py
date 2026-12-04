"""Check exact metric duality, both construction directions, and nested minimizers."""

from fractions import Fraction
from itertools import combinations
from math import atan2, cos, pi, sin
from random import Random

from boundary_dual import (
    Embedding, disk_dual, distances, minimum_interval_cut, optimal_interval_cuts, reverse_dual,
)


def embed(points, arcs, terminals, rng):
    edges = tuple((u, v, Fraction(rng.randrange(8), rng.randrange(1, 8))) for u, v in arcs)
    around = [[] for _ in points]
    for index, (u, v) in enumerate(arcs):
        for side, (a, b) in enumerate(((u, v), (v, u))):
            x, y = points[a]
            x1, y1 = points[b]
            around[a].append((atan2(y1 - y, x1 - x), 2 * index + side))
    rotations = tuple(tuple(dart for _, dart in sorted(items)) for items in around)
    return Embedding(edges, rotations, terminals)


def star(n, rng):
    points = [(0, 0)]
    points += [(cos(2 * pi * i / n), sin(2 * pi * i / n)) for i in range(n)]
    terminals = tuple(range(1, n + 1))
    return embed(points, [(0, v) for v in terminals], terminals, rng)


def ring(n, rng):
    points = [(radius * cos(2 * pi * i / n), radius * sin(2 * pi * i / n))
              for radius in (1, 2) for i in range(n)]
    arcs = [(i, (i + 1) % n) for i in range(n)] + [(i, n + i) for i in range(n)]
    return embed(points, arcs, tuple(range(n, 2 * n)), rng)


def grid(width, height, rng):
    points = [(x, y) for y in range(height) for x in range(width)]
    arcs = [(a, b) for a, b in combinations(range(len(points)), 2)
            if sum(abs(x - y) for x, y in zip(points[a], points[b])) == 1]
    center_x = (width - 1) / 2
    center_y = (height - 1) / 2
    attachments = sorted(
        (atan2(y - center_y, x - center_x), i, x, y)
        for i, (x, y) in enumerate(points)
        if x in (0, width - 1) or y in (0, height - 1)
    )
    first_terminal = len(points)
    for _, parent, x, y in attachments:
        arcs.append((parent, len(points)))
        points.append((x + (x - center_x) / 4, y + (y - center_y) / 4))
    return embed(points, arcs, tuple(range(first_terminal, len(points))), rng)


def assert_check(primal):
    dual = disk_dual(primal)
    assert len(dual.hidden) == primal.bounded_faces
    reverse, leaves = reverse_dual(dual)
    assert len(reverse) - len({v for edge in reverse for v in edge[:2]}) + 1 == len(dual.hidden)
    checked = 0
    for i, start in enumerate(primal.terminals):
        distance = distances(primal.edges, start)
        recovered = distances(reverse, leaves[i])
        smallest = frozenset()
        for j in range(i + 1, len(primal.terminals)):
            cut, choices = optimal_interval_cuts(dual, i, j)
            selected = frozenset.intersection(*choices)
            assert selected in choices
            assert minimum_interval_cut(dual, i, j) == (cut, selected)
            assert smallest <= selected
            smallest = selected
            assert cut == distance[primal.terminals[j]], (i, j, dual)
            assert recovered[leaves[j]] == cut
            checked += 1
    return checked


def main():
    rng = Random(48287)
    inputs = [builder(n, rng) for builder in (star, ring) for n in range(3, 12) for _ in range(4)]
    inputs += [grid(w, h, rng) for w in (2, 3, 4) for h in (2, 3, 4) for _ in range(2)]
    checked = sum(map(assert_check, inputs))
    for primal in inputs[:10] + inputs[-4:]:
        flipped = Embedding(primal.edges, tuple(tuple(reversed(r)) for r in primal.rotations),
                            primal.terminals)
        checked += assert_check(flipped)
    print(f"Checked {len(inputs)+14} embeddings and {checked} exact terminal pairs in both directions")


if __name__ == "__main__":
    main()
