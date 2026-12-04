"""Exact replay of the A2 refinement obstruction and a weak planar drawing."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

INPUT = {"a": (0, 2), "b": (0, 3), "c": (0, 4), "d": (1, 3), "e": (1, 6), "f": (3, 5)}
TAXA = tuple(f"x{i}" for i in range(7))
BOUNDARY = ("x0", "p", "x1", "x2", "x3", "q", "x4", "x5", "x6")
VERTICES = set(BOUNDARY)
CORE_LABELS = ("cb", "a", "ed", "a", "db", "f", "c", "f", "e", "be", "c")
ORDERED_EDGES = list(zip(BOUNDARY, BOUNDARY[1:] + BOUNDARY[:1])) + [("p", "q"), ("q", "x6")]
BITS = dict(zip(BOUNDARY, map(frozenset, ("", "bc", "abc", "abcde", "bcde", "ce", "cef", "ef", "e"))))
STANDARD_ORDER = ("cb", "a", "ed", "a", "bd", "f", "c", "f", "e", "eb", "c")


def crosses(a, b):
    i, j = INPUT[a]
    k, l = INPUT[b]
    return len({i, j, k, l}) == 4 and (i < k < j) != (i < l < j)


def incident(a, b):
    return crosses(a, b) or bool(set(INPUT[a]) & set(INPUT[b]))


def block_labels(word, cuts):
    return [set(word[k % len(word)] for k in range(i + 1, j + 1))
            for i, j in zip(cuts, cuts[1:] + (cuts[0] + len(word),))]


def check_a2():
    events = []
    for i, taxon in enumerate(TAXA):
        events.append(taxon)
        group = sorted((((b if i == a else a) - i) % 7, s) for s, (a, b) in INPUT.items()
                       if i in (a, b))
        events.extend(label for _, label in reversed(group))
    endpoint_word = "".join(token for token in events if token in INPUT)
    assert endpoint_word == "cbaedadbfcfe"
    for position, pseudo in reversed([(1, "p"), (7, "q")]):
        ends = [i for i, token in enumerate(events) if token in INPUT]
        events.insert(ends[position] + 1, pseudo)
    assert [x for x in events if x not in INPUT] == list(BOUNDARY)

    forest = {("a", "d"), ("a", "e"), ("b", "e"), ("c", "e"), ("c", "f")}
    assert {(a, b) for a, b in combinations(INPUT, 2) if crosses(a, b)} == forest
    cuts = (1, 7, 10)
    assert all(all(incident(a, b) for a, b in combinations(block, 2))
               for block in block_labels(endpoint_word, cuts))
    required = [(0, 4), (4, 9), (10, 11)]
    assert all(not incident(endpoint_word[i], endpoint_word[j]) for i, j in required)
    assert sum(j - i for i, j in required) == len({k for i, j in required for k in range(i, j)})
    shorter = 0
    for count in (1, 2):
        for smaller in combinations(range(len(endpoint_word)), count):
            assert any(any(not incident(a, b) for a, b in combinations(block, 2))
                       for block in block_labels(endpoint_word, smaller))
            shorter += 1
    greedy, block = [1], set()
    for k in range(2, 14):
        label = endpoint_word[k % 12]
        if any(not incident(label, old) for old in block):
            greedy.append((k - 1) % 12)
            block.clear()
        block.add(label)
    assert tuple(greedy) == cuts

    on = set()
    start = 0
    for k, event in enumerate(events):
        if event in INPUT:
            on.symmetric_difference_update([event])
        else:
            assert on == BITS[event]
            if k:
                assert "".join(events[start + 1:k]) == CORE_LABELS[BOUNDARY.index(event) - 1]
            start = k
    assert "".join(events[start + 1:]) == CORE_LABELS[8]
    part = {"p", "q", "x6"}
    projected = {
        s: {x for x in part if (s in BITS[x]) != (s in BITS["q"])} for s in INPUT
    }
    assert {s: support for s, support in projected.items() if support} == {
        "b": {"p"}, "e": {"p"}, "c": {"x6"},
    }
    assert all(set(tags) == BITS[x] ^ BITS[y] for (x, y), tags in zip(ORDERED_EDGES, CORE_LABELS))
    return shorter


def all_distances(vertices, edges):
    distance = {(x, y): 0 if x == y else float("inf") for x in vertices for y in vertices}
    for x, y, w in edges:
        distance[x, y] = distance[y, x] = min(distance[x, y], w)
    for z in vertices:
        for x in vertices:
            for y in vertices:
                distance[x, y] = min(distance[x, y], distance[x, z] + distance[z, y])
    return distance


def taxa_target(i, j, weights):
    return sum(weights[s] for s, (a, b) in INPUT.items() if (a < i <= b) != (a < j <= b))


def check_distances():
    rng = Random(310)
    vectors = [dict.fromkeys(INPUT, 1)] + [{s: rng.randint(1, 100) for s in INPUT} for _ in range(66)]
    for weights in vectors:
        edges = [(a, b, sum(weights[s] for s in tags))
                 for (a, b), tags in zip(ORDERED_EDGES, CORE_LABELS)]
        dist = all_distances(VERTICES, edges)
        for i, j in combinations(range(7), 2):
            assert dist[TAXA[i], TAXA[j]] == taxa_target(i, j, weights)
        expected = weights["d"] + weights["e"] + 2 * min(weights["a"], weights["b"])
        assert dist["p", "x3"] == expected
        for edge in edges:
            pruned = all_distances(VERTICES, [e for e in edges if e != edge])
            assert any(pruned[x, y] > dist[x, y] for x, y in combinations(TAXA, 2))
    return len(vectors)


def refine(orders):
    parts = []
    positions = dict(BITS)
    for i, ((x, y), labels, order) in enumerate(zip(ORDERED_EDGES, CORE_LABELS, orders)):
        assert sorted(labels) == sorted(order)
        through = [x] + [(i, j) for j in range(1, len(order))] + [y]
        current = BITS[x]
        for a, b, s in zip(through, through[1:], order):
            current = current ^ {s}
            if b == y:
                assert current == BITS[y]
            else:
                positions[b] = current
            parts.append((i, a, b, s))
    return positions, parts


def check_cut_conditions(positions, pieces):
    for split in INPUT:
        pending = set(positions)
        groups = []
        while pending:
            anchor = pending.pop()
            group = [anchor]
            for v in group:
                for _, a, b, s in pieces:
                    if s == split:
                        continue
                    u = b if a == v else a if b == v else None
                    if u in pending:
                        pending.remove(u)
                        group.append(u)
            groups.append(set(group))
        a, b = INPUT[split]
        expected = frozenset(TAXA[a + 1:b + 1])
        assert {frozenset(g & set(TAXA)) for g in groups} == {expected, frozenset(TAXA) - expected}


def check_all_subdivisions():
    checks = 0
    for order in product(*(permutations(tags) for tags in CORE_LABELS)):
        positions, parts = refine(order)
        check_cut_conditions(positions, parts)
        dist = all_distances(positions, [(a, b, 1) for _, a, b, s in parts])
        assert dist["p", "x3"] == 4 and len(positions["p"] ^ positions["x3"]) == 2
        checks += 1
    return checks


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def strictly_between(a, b, c):
    return (c not in (a, b) and turn(a, b, c) == 0
            and all(min(a[i], b[i]) <= c[i] <= max(a[i], b[i]) for i in range(2)))


def inside(point, cycle):
    winding = 0
    for a, b in cycle:
        if a[1] <= point[1] < b[1] and turn(a, b, point) > 0:
            winding += 1
        if b[1] <= point[1] < a[1] and turn(a, b, point) < 0:
            winding -= 1
    return winding != 0


def check_drawing():
    parameters = (Q(4, 5), Q(5, 4), Q(25, 12), Q(25, 12), Q(-35, 8), Q(-25, 12))
    vectors = {s: ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))
               for s, t in zip(INPUT, parameters)}
    assert all(x * x + y * y == 1 for x, y in vectors.values())
    positions, pieces = refine(STANDARD_ORDER)
    locations = {v: tuple(sum(vectors[s][i] for s in profile) for i in range(2))
                 for v, profile in positions.items()}
    assert len(set(locations.values())) == len(positions)
    segments = [(i, locations[a], locations[b]) for i, a, b, _ in pieces]
    for (_, a, b), (_, c, d) in combinations(segments, 2):
        assert not any(strictly_between(x, y, p) for x, y, p in
                       [(a, b, c), (a, b, d), (c, d, a), (c, d, b)])
        assert not (turn(a, b, c) * turn(a, b, d) < 0 and turn(c, d, a) * turn(c, d, b) < 0)
    cycle = [(a, b) for i, a, b in segments if i < 9]
    for i, a, b in segments:
        if i >= 9:
            assert inside(tuple((a[j] + b[j]) / 2 for j in range(2)), cycle)
    return len(segments)


if __name__ == "__main__":
    print("All smaller partitions ruled out:", check_a2())
    print("Positive weight vectors with unchanged pruning:", check_distances())
    print("Exact label-preserving subdivisions checked:", check_all_subdivisions())
    print("Segments in the rational parallel-edge drawing:", check_drawing())
