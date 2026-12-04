"""Exact certificate and native-score interface for single-cherry BME beam search."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

Q = Fraction


@dataclass(frozen=True)
class State:
    forest: tuple
    distance: tuple
    offset: Q


@dataclass(frozen=True)
class Result:
    tree: tuple
    lower: Q
    upper: Q
    fanout_exclusions: int
    width_discards: int


def contract(state, i, j):
    """Indices are in the current forest. Append the new cherry parent."""
    d = state.distance
    kept = [k for k in range(len(d)) if k not in (i, j)]
    averages = tuple((d[i][k] + d[j][k]) / 2 for k in kept)
    return State(
        tuple(state.forest[k] for k in kept) + ((state.forest[i], state.forest[j]),),
        tuple(tuple(d[k][l] for l in kept) + (a,) for k, a in zip(kept, averages))
        + (averages + (Q(0),),),
        state.offset + d[i][j] / 2,
    )


def row_cost(first_three):
    a, b, c = first_three
    return (2 * a + b + c) / 4


def row_bound(distance):
    m = len(distance)
    if m == 3:
        return sum(distance[i][j] for i, j in combinations(range(m), 2)) / 2
    return sum(
        row_cost(sorted(d for j, d in enumerate(row) if i != j)[:3])
        for i, row in enumerate(distance)
    ) / 2


def merge_bounds(state):
    """All conditional lower bounds in O(m³) arithmetic, with no child matrices."""
    d = state.distance
    m = len(d)
    if m == 4:
        return {pair: _terminal_cost(contract(state, *pair))
                for pair in combinations(range(m), 2)}

    near = [
        sorted((d[i][j], j) for j in range(m) if j != i)[:5]
        for i in range(m)
    ]
    bounds = {}
    for i, j in combinations(range(m), 2):
        averages = []
        retained_rows = Q(0)
        for k, neighbors in enumerate(near):
            if k in (i, j):
                continue
            a = (d[i][k] + d[j][k]) / 2
            averages.append(a)
            old = [value for value, neighbor in neighbors if neighbor not in (i, j)]
            retained_rows += row_cost(sorted(old[:3] + [a])[:3])
        lowest = []
        for a in averages:
            lowest = sorted(lowest + [a])[:3]
        bounds[i, j] = state.offset + d[i][j] / 2 + (retained_rows + row_cost(lowest)) / 2
    return bounds


def two_cherry_bound(distance):
    """Add the cheapest penalty from two disjoint required cherry partners."""
    m = len(distance)
    if m == 3:
        return row_bound(distance)
    near = [
        sorted((d, j) for j, d in enumerate(row) if i != j)[:3]
        for i, row in enumerate(distance)
    ]
    floors = [row_cost([d for d, _ in row]) for row in near]

    def penalty(i, j):
        a, b = [d for d, k in near[i] if k != j][:2]
        return distance[i][j] / 2 + (a + b) / 4 - floors[i]

    edges = sorted((penalty(i, j) + penalty(j, i), i, j)
                   for i, j in combinations(range(m), 2))
    best = min(
        cost + next(other for other, k, l in edges
                    if k not in (i, j) and l not in (i, j))
        for cost, i, j in edges
    )
    return (sum(floors) + best) / 2


def profile_order(delta):
    """Skums equation (33) and the ensuing full-row profile scores."""
    return sorted(
        combinations(range(len(delta)), 2),
        key=lambda pair: sum(abs(a - b) for a, b in zip(delta[pair[0]], delta[pair[1]])),
    )


def separation_order(levels):
    """The off-diagonal normalized matrices B^(k) in Skums §2.4."""
    pairs = list(combinations(range(len(levels[0])), 2))
    counts = dict.fromkeys(pairs, 0)
    for matrix in levels:
        strongest = max(matrix[i][j] for i, j in pairs)
        for i, j in pairs:
            counts[i, j] += matrix[i][j] == strongest
    return sorted(pairs, key=lambda pair: -counts[pair])


def _initial_state(distance):
    d = tuple(tuple(map(Q, row)) for row in distance)
    m = len(d)
    if m < 3 or any(len(row) != m for row in d):
        raise ValueError("expected a square distance matrix on at least three leaves")
    if any(d[i][i] or d[i][j] != d[j][i] for i in range(m) for j in range(m)):
        raise ValueError("expected a symmetric distance matrix with zero diagonal")
    return State(tuple(range(m)), d, Q(0))


def _terminal_cost(state):
    return state.offset + row_bound(state.distance)


def _greedy_incumbent(start):
    state = start
    while len(state.forest) > 3:
        bounds = merge_bounds(state)
        state = contract(state, *min(bounds, key=bounds.__getitem__))
    return state


def beam_search(distance, width, fanout=None, ranker=None, certified_bound=None):
    """ranker(D) orders a parent's pairs, e.g. using profile_order(solve_sdp(D)).

    Optional certified_bound(D) must be an exact or outward-rounded lower bound
    for unrestricted BME on D. Use native SDP ranks freely, including capped
    or floating ones. No value returned by a ranker enters the certificate.
    """
    if width < 1 or (fanout is not None and fanout < 1):
        raise ValueError("width and finite fanout must be positive")
    start = _initial_state(distance)
    incumbent = _greedy_incumbent(start)
    upper = _terminal_cost(incumbent)
    unresolved_lower = upper
    exclusions = discards = 0
    beam = [start] if len(start.forest) > 3 else []
    while beam:
        candidates = []
        for parent_number, state in enumerate(beam):
            bounds = merge_bounds(state)
            order = list(ranker(state.distance)) if ranker else sorted(bounds, key=bounds.__getitem__)
            if len(order) != len(bounds) or set(order) != set(bounds):
                raise ValueError("ranker must return a permutation of current pairs")
            for rank, pair in enumerate(order):
                lower = bounds[pair]
                if lower >= upper:
                    continue
                if fanout is not None and rank >= fanout:
                    exclusions += 1
                    unresolved_lower = min(unresolved_lower, lower)
                    continue
                if len(state.forest) == 4:
                    incumbent = contract(state, *pair)
                    upper = lower
                    continue
                child = None
                if certified_bound is not None:
                    child = contract(state, *pair)
                    lower = max(lower, child.offset + Q(certified_bound(child.distance)))
                    if lower >= upper:
                        continue
                candidates.append((lower, rank, parent_number, pair, child))
        candidates = [candidate for candidate in candidates if candidate[0] < upper]
        candidates.sort(key=lambda candidate: candidate[:4])
        if len(candidates) > width:
            discards += len(candidates) - width
            unresolved_lower = min(unresolved_lower, candidates[width][0])
        beam = [
            child if child is not None else contract(beam[parent], *pair)
            for _, _, parent, pair, child in candidates[:width]
        ]
    lower = max(row_bound(start.distance), min(upper, unresolved_lower))
    return Result(incumbent.forest, lower, upper, exclusions, discards)
