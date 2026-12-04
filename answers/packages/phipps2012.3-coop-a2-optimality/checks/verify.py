"""Replay the nine-taxon A2 run and competing COOP realization."""

from collections import defaultdict
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations

TAXA = tuple(f"x{i}" for i in range(9))
SPLITS = {
    "a": (0, 5, 3), "b": (0, 7, 11), "c": (1, 3, 11), "d": (1, 4, 1),
    "e": (1, 5, 6), "f": (2, 4, 5), "g": (2, 5, 6), "h": (2, 6, 1),
    "i": (3, 6, 5), "j": (3, 7, 6), "k": (5, 7, 1), "l": (5, 8, 6),
}
PART_SLOTS = {1: "x1", 5: "q", 13: "r", 21: "s"}
OUTER_WEIGHTS = (14, 18, 1, 11, 22, 6, 6, 16, 6, 7, 11, 6)
INNER = [("x1", "z", 7), ("q", "z", 12), ("r", "z", 11), ("s", "x1", 9)]
REFERENCE_WEIGHTS = (14, 6, 12, 12, 22, 6, 22, 6, 18, 6)
REFERENCE_TAXA = tuple(f"y{i}" for i in (0, 1, 3, 4, 5, 6, 7, 8, 9))
ESSENTIAL = [
    (0, 1, 14, 26), (1, 2, 18, 20), (2, 5, 30, 42), (3, 7, 46, 56),
    (3, 5, 28, 40), (4, 8, 50, 72), (5, 8, 44, 78), (3, 6, 50, 52),
    (6, 8, 24, 54), (7, 8, 18, 60), (0, 6, 30, 36), (0, 6, 30, 36),
]


def crossing(a, b):
    x, y, _ = SPLITS[a]
    u, v, _ = SPLITS[b]
    return len({x, y, u, v}) == 4 and (x < u < y) != (x < v < y)


def incident(a, b):
    return crossing(a, b) or bool(set(SPLITS[a][:2]) & set(SPLITS[b][:2]))


def perturbed_events():
    result = []
    for i, taxon in enumerate(TAXA):
        result.append(taxon)
        ordered = []
        for split, (left, right, _) in SPLITS.items():
            if i in (left, right):
                other = right if i == left else left
                ordered.append(((other - i) % len(TAXA), split))
        result.extend(split for _, split in sorted(ordered, reverse=True))
    return result


def blocks(word, cuts):
    for left, right in zip(cuts, cuts[1:] + (cuts[0] + len(word),)):
        yield set(word[i % len(word)] for i in range(left + 1, right + 1))


def check_partition(events):
    word = tuple(e for e in events if e in SPLITS)
    assert "".join(word) == "baedchgfcjifdgealkihkjbl"
    chosen = tuple(PART_SLOTS)
    assert list(blocks(word, chosen)) == [set(s) for s in ("cdeh", "cdfgij", "aehijkl", "abl")]
    assert all(all(incident(a, b) for a, b in combinations(labels, 2))
               for labels in blocks(word, chosen))

    banning_arcs = [(0, 2), (2, 7), (11, 14), (19, 22)]
    assert all(not incident(word[i], word[j]) for i, j in banning_arcs)
    assert sum(j - i for i, j in banning_arcs) == len(
        {slot for i, j in banning_arcs for slot in range(i, j)})
    checked = 0
    for k in range(1, 4):
        for cuts in combinations(range(len(word)), k):
            assert any(any(not incident(a, b) for a, b in combinations(labels, 2))
                       for labels in blocks(word, cuts))
            checked += 1

    tree = ("ah", "ai", "aj", "hc", "hd", "he", "hk", "hl", "if", "ig", "lb")
    seen = {"a"}
    for a, b in tree:
        assert crossing(a, b) and a in seen and b not in seen
        seen.add(b)
    assert seen == set(SPLITS)
    assert not incident("b", "e")

    for_start_q = [5]
    seen = set()
    for k in range(6, 6 + len(word)):
        label = word[k % len(word)]
        if any(not incident(label, old) for old in seen):
            for_start_q.append((k - 1) % len(word))
            seen.clear()
        seen.add(label)
    assert for_start_q == [5, 13, 21, 1]
    return checked


def circle_edges(points, weights):
    return [(a, b, w) for (a, b), w in
            zip(zip(points, points[1:] + points[:1]), weights, strict=True)]


def a2_outer_and_coordinates(events):
    expanded = []
    endpoint = 0
    for token in events:
        expanded.append(token)
        if token in SPLITS:
            if endpoint in PART_SLOTS and PART_SLOTS[endpoint] not in TAXA:
                expanded.append(PART_SLOTS[endpoint])
            endpoint += 1
    previous, pending = None, 0
    outer, coordinates, active = [], {}, set()
    for token in expanded:
        if token in SPLITS:
            active.symmetric_difference_update([token])
            pending += SPLITS[token][2]
        else:
            coordinates[token] = frozenset(active)
            if previous is not None:
                outer.append((previous, token, pending))
            previous, pending = token, 0
    outer.append((previous, expanded[0], pending))
    assert not active and tuple(w for _, _, w in outer) == OUTER_WEIGHTS

    projected = defaultdict(int)
    part = set(PART_SLOTS.values())
    for split, (_, _, weight) in SPLITS.items():
        support = frozenset(p for p in part if split in coordinates[p])
        # Choose the part avoiding x1, omitting constant splits.
        if "x1" in support:
            support = part - support
        if support:
            projected[frozenset(support)] += weight
    assert projected == {frozenset(("q", "r")): 7, frozenset(("q",)): 12,
                         frozenset(("r",)): 11, frozenset(("s",)): 9}
    return outer


def distances(edges, points):
    neighbors = defaultdict(list)
    for a, b, value in edges:
        assert value > 0
        neighbors[a].append((b, value))
        neighbors[b].append((a, value))
    result = {}
    for source in points:
        queue = [(0, source)]
        best = {source: 0}
        while queue:
            cost, node = heappop(queue)
            if best[node] != cost:
                continue
            for neighbor, length in neighbors[node]:
                candidate = cost + length
                if candidate < best.get(neighbor, float("inf")):
                    best[neighbor] = candidate
                    heappush(queue, (candidate, neighbor))
        result[source] = best
    return result


def target(i, j):
    return sum(w for a, b, w in SPLITS.values() if (a < i <= b) != (a < j <= b))


def face_count(edges):
    return len(edges) - len({node for a, b, _ in edges for node in (a, b)}) + 1


def verify_embedding(edges, cycle, center_name=None):
    positions = {v: (i, i * i) for i, v in enumerate(cycle)}
    if center_name is not None:
        positions[center_name] = tuple(
            Fraction(sum(positions[name][axis] for name in ("x1", "q", "r")), 3)
            for axis in range(2)
        )

    def turn(a, b, c):
        ax, ay = positions[a]
        bx, by = positions[b]
        cx, cy = positions[c]
        return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)

    assert len(set(positions.values())) == len(positions)
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        assert all(turn(a, b, p) > 0 for p in positions if p not in (a, b))
    for a, b, _ in edges:
        for p in positions:
            if p in (a, b) or turn(a, b, p) != 0:
                continue
            assert not all(min(positions[a][axis], positions[b][axis]) <= positions[p][axis]
                           <= max(positions[a][axis], positions[b][axis]) for axis in range(2))
    for (a, b, _), (c, d, _) in combinations(edges, 2):
        assert not (turn(a, b, c) * turn(a, b, d) < 0 and turn(c, d, a) * turn(c, d, b) < 0)


def test_vertex_sum(a2, reference):
    for replicas in range(1, 8):
        def glue(edges, anchor):
            glued = []
            for i in range(replicas):
                rename = {v: ("anchor" if v == anchor else f"{i}:{v}")
                          for a, b, _ in edges for v in (a, b)}
                glued.extend((rename[a], rename[b], w) for a, b, w in edges)
            return glued

        left, right = glue(a2, "x0"), glue(reference, "y0")
        assert face_count(left) == 4 * replicas
        assert face_count(right) == 3 * replicas
        left_points = ["anchor"] + [f"{rep}:{x}" for rep in range(replicas) for x in TAXA[1:]]
        right_points = ["anchor"] + [f"{rep}:{y}" for rep in range(replicas) for y in REFERENCE_TAXA[1:]]
        ldist, rdist = distances(left, left_points), distances(right, right_points)
        for i, j in combinations(range(len(left_points)), 2):
            assert ldist[left_points[i]][left_points[j]] == rdist[right_points[i]][right_points[j]]


def main():
    events = perturbed_events()
    checked = check_partition(events)
    outer = a2_outer_and_coordinates(events)
    a2 = outer + INNER
    reference = circle_edges(tuple(f"y{i}" for i in range(10)), REFERENCE_WEIGHTS)
    reference.extend([("y1", "y8", 16), ("y2", "y6", 18)])
    verify_embedding(a2, tuple(a for a, _, _ in outer), "z")
    verify_embedding(reference, tuple(f"y{i}" for i in range(10)))
    actual, optimal_upper = distances(a2, TAXA), distances(reference, REFERENCE_TAXA)
    for i, j in combinations(range(len(TAXA)), 2):
        assert actual[TAXA[i]][TAXA[j]] == target(i, j) == optimal_upper[REFERENCE_TAXA[i]][REFERENCE_TAXA[j]]
    for edge, (i, j, before, after) in zip(outer, ESSENTIAL, strict=True):
        cut = distances([e for e in a2 if e != edge], [TAXA[i]])
        assert target(i, j) == before < after == cut[TAXA[i]][TAXA[j]]
    for edge in INNER:
        cut = distances([e for e in a2 if e != edge], TAXA)
        assert any(cut[TAXA[i]].get(TAXA[j], float("inf")) > target(i, j)
                   for i, j in combinations(range(len(TAXA)), 2))
    assert face_count(a2) == 4 and face_count(reference) == 3
    test_vertex_sum(a2, reference)
    print(f"{checked} smaller partitions infeasible; all 36 terminal distances agree.")
    print("All 16 A2 edges essential; validated four versus three faces and seven vertex sums.")


if __name__ == "__main__":
    main()
