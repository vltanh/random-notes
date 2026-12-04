"""Exact replay of the four-split example and tests of the inscription formula."""

from collections import Counter
from itertools import combinations, product
from random import Random


def crossing(a, b):
    left, right = a
    first, second = b
    return len(set(a + b)) == 4 and (left < first < right) != (left < second < right)


def incident(a, b):
    return bool(set(a) & set(b)) or crossing(a, b)


def branch_reached(chords):
    if all(incident(a, b) for a, b in combinations(chords, 2)):
        return False
    seen, pending = {chords[0]}, [chords[0]]
    for current in pending:
        for candidate in chords:
            if candidate not in seen and crossing(current, candidate):
                seen.add(candidate)
                pending.append(candidate)
    return len(seen) == len(chords)


def schedule(n, chords):
    """Even positions hold original taxa or endpoints, odd positions are free."""
    events = []
    for gap in range(n):
        events.append(("taxon", gap))
        shared = [
            ((other - gap) % n, index)
            for index, ends in enumerate(chords)
            if gap in ends
            for other in ends
            if other != gap
        ]
        events.extend(("endpoint", i) for _, i in sorted(shared, reverse=True))
    return events


def cut_options(events):
    boundary = [2 * pos for pos, (kind, _) in enumerate(events) if kind == "endpoint"]
    period = 2 * len(events)
    return boundary, [
        tuple((left + step) % period for step in range(1, right - left))
        for left, right in zip(boundary, boundary[1:] + [boundary[0] + period])
    ]


def minimum_partitions(chords, events):
    endpoints, slots = cut_options(events)
    ids = [events[pos // 2][1] for pos in endpoints]
    total = len(ids)
    allowed = set()
    for left in range(total):
        labels = set()
        for size in range(1, total + 1):
            right = (left + size) % total
            new = ids[right]
            if any(not incident(chords[new], chords[old]) for old in labels):
                break
            labels.add(new)
            allowed.add((left, right))
    for count in range(1, total + 1):
        choices = [
            cuts
            for cuts in combinations(range(total), count)
            if all(edge in allowed for edge in zip(cuts, cuts[1:] + cuts[:1]))
        ]
        if choices:
            for cuts in choices:
                yield from product(*(slots[i] for i in cuts))
            return


def table(events, weights):
    period = len(events) * 2
    coordinates, prefix = [], [0]
    state = 0
    for location in range(period):
        coordinates.append(state)
        kind, index = events[location // 2]
        if location % 2 == 0 and kind == "endpoint":
            state ^= 1 << index
            prefix.append(prefix[-1] + weights[index])
        else:
            prefix.append(prefix[-1])
    assert state == 0

    def target(x, y):
        difference = coordinates[x] ^ coordinates[y]
        return sum(weight for i, weight in enumerate(weights) if difference & (1 << i))

    def clockwise(x, y):
        if x <= y:
            return prefix[y] - prefix[x]
        return prefix[-1] + prefix[y] - prefix[x]

    def boundary(x, y):
        return min(clockwise(x, y), clockwise(y, x))

    return target, clockwise, boundary


def intact_gaps(events, parts):
    block_by_gap = {}
    gap = 0
    ordered = sorted(parts)
    for index, (kind, label) in enumerate(events):
        if kind == "taxon":
            gap = label
        else:
            owner = next((p for p in ordered if p > index * 2), ordered[0])
            if block_by_gap.setdefault(gap, owner) != owner:
                return False
    return True


def cycle_and_inscription(events, weights, parts, subdivide=False):
    target, clockwise, boundary = table(events, weights)
    taxa = [2 * pos for pos, (kind, _) in enumerate(events) if kind == "taxon"]
    vertices = sorted(set(taxa) | set(parts))
    edges = [(x, y, clockwise(x, y)) for x, y in zip(vertices, vertices[1:] + vertices[:1])]
    extra = 2 * len(events)
    for p, q in combinations(parts, 2):
        weight = target(p, q)
        if subdivide:
            edges.extend([(p, extra, weight // 2), (extra, q, weight - weight // 2)])
            vertices.append(extra)
            extra += 1
        else:
            edges.append((p, q, weight))
    distance = {(x, y): 0 if x == y else float("inf") for x in vertices for y in vertices}
    for x, y, value in edges:
        distance[x, y] = distance[y, x] = min(distance[x, y], value)
    for z in vertices:
        for x in vertices:
            for y in vertices:
                distance[x, y] = min(distance[x, y], distance[x, z] + distance[z, y])
    # Separate min-plus calculation of Proposition 1.
    first = {(x, q): min(boundary(x, p) + target(p, q) for p in parts)
             for x in taxa for q in parts}
    outcome = {}
    for i, j in combinations(range(len(taxa)), 2):
        x, y = taxa[i], taxa[j]
        formula = min(boundary(x, y), min(first[x, q] + boundary(q, y) for q in parts))
        assert distance[x, y] == formula >= target(x, y)
        outcome[i, j] = (target(x, y), formula)
    return outcome


def witness_checks():
    chords = ((0, 2), (0, 3), (1, 4), (3, 5))
    events = schedule(6, chords)
    assert events == [
        ("taxon", 0), ("endpoint", 1), ("endpoint", 0), ("taxon", 1),
        ("endpoint", 2), ("taxon", 2), ("endpoint", 0), ("taxon", 3),
        ("endpoint", 1), ("endpoint", 3), ("taxon", 4), ("endpoint", 2),
        ("taxon", 5), ("endpoint", 3),
    ]
    bad, good = (3, 17), (3, 14)
    minimizers = set(minimum_partitions(chords, events))
    assert bad in minimizers and good in minimizers and all(len(p) == 2 for p in minimizers)
    assert branch_reached(chords) and not intact_gaps(events, bad)
    rng = Random(42)
    cases = [(1, 1, 1, 1)] + [tuple(rng.randrange(1, 101) for _ in chords) for _ in range(256)]
    for weights in cases:
        a, b, c, d = weights
        counterexample = cycle_and_inscription(events, weights, bad)
        repaired = cycle_and_inscription(events, weights, good)
        assert counterexample[0, 3] == (b + c, b + c + 2 * min(a, b, d))
        assert all(exact == actual for exact, actual in repaired.values())
        assert all(exact > 0 for exact, _ in counterexample.values())
    return len(cases)


def exhaustive_checks():
    counts = Counter()
    rng = Random(1160)
    for n in range(4, 7):
        pool = tuple((a, b) for a, b in combinations(range(n), 2) if 1 < b - a < n - 1)
        for size in range(3, len(pool) + 1):
            for chords in combinations(pool, size):
                if not branch_reached(chords):
                    continue
                counts["systems"] += 1
                events = schedule(n, chords)
                weights = tuple(rng.randrange(1, 9) for _ in chords)
                for parts in minimum_partitions(chords, events):
                    counts["minimum partitions"] += 1
                    result = cycle_and_inscription(events, weights, parts, subdivide=True)
                    exact = all(target == graph for target, graph in result.values())
                    counts["terminal pairs"] += len(result)
                    if not exact:
                        counts["failing minimum partitions"] += 1
                    if intact_gaps(events, parts):
                        assert exact
                        counts["intact minimum partitions"] += 1

                taxon_parts = [2 * pos for pos, (kind, _) in enumerate(events)
                               if kind == "taxon"]
                assert intact_gaps(events, taxon_parts)
                result = cycle_and_inscription(events, weights, taxon_parts, subdivide=True)
                assert all(target == graph for target, graph in result.values())
                counts["intact full partitions"] += 1
    return dict(counts)


if __name__ == "__main__":
    print("Positive witness weight tuples:", witness_checks(), flush=True)
    print("Exact census:", exhaustive_checks(), flush=True)
