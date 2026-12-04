"""Orient a single dated NMSC cycle using between-component MRCA times.

Observations are complete maps from unordered representative pairs to half
the clock-scaled gene-tree path distance. Use a fixed cyclic ordering.
"""
from heapq import nsmallest
from itertools import combinations
from math import comb, isfinite


def pair(a, b):
    return frozenset((a, b))


def all_pairs(labels):
    return {pair(a, b) for a, b in combinations(labels, 2)}


def near_extreme(data, tolerance, maximum):
    pivot = (max if maximum else min)(data.values())
    return {edge for edge, value in data.items() if abs(value - pivot) <= tolerance}


def omitted(labels, edges):
    return labels.difference(set().union(*edges))


def complete_bipartite(edges, vertices):
    if not vertices:
        return False
    u = next(iter(vertices))
    right = {v for v in vertices if pair(u, v) in edges}
    left = vertices - right
    return bool(right) and edges == {pair(a, b) for a in left for b in right}


def decode_with_root(cycle, cutoffs, tolerance):
    """Return (hybrid, root-side label), or None for an unmatched pattern."""
    d = len(cycle)
    labels = set(cycle)
    if d < 4 or len(labels) != d:
        raise ValueError("need at least four distinct cyclic labels")
    if tolerance < 0 or not isfinite(tolerance):
        raise ValueError("tolerance must be finite and nonnegative")
    if cutoffs.keys() != all_pairs(cycle) or not all(map(isfinite, cutoffs.values())):
        raise ValueError("need one finite cutoff for every pair")

    largest = near_extreme(cutoffs, tolerance, maximum=True)
    missing = omitted(labels, largest)
    if len(missing) == 1 and complete_bipartite(largest, labels - missing):
        return next(iter(missing)), None
    if missing or len(largest) != d - 1:
        return None

    common = set.intersection(*(set(edge) for edge in largest))
    if len(common) != 1:
        return None
    anchor = next(iter(common))
    interior = {edge: value for edge, value in cutoffs.items() if anchor not in edge}
    inner_largest = near_extreme(interior, tolerance, maximum=True)
    inner_missing = omitted(labels - {anchor}, inner_largest)
    if len(inner_missing) == 1 and complete_bipartite(inner_largest, labels - {anchor} - inner_missing):
        return next(iter(inner_missing)), anchor
    if inner_missing or len(inner_largest) != d - 2:
        return None
    if len(set.intersection(*(set(edge) for edge in inner_largest))) != 1:
        return None

    closest = near_extreme(interior, tolerance, maximum=False)
    if len(closest) != 1:
        return None
    i = cycle.index(anchor)
    neighbors = {cycle[(i - 1) % d], cycle[(i + 1) % d]}
    hybrid = neighbors.intersection(next(iter(closest)))
    if len(hybrid) == 1:
        return next(iter(hybrid)), anchor
    return None


def decode(cycle, cutoffs, tolerance):
    result = decode_with_root(cycle, cutoffs, tolerance)
    return result[0] if result is not None else None


def fit(cycle, observations, max_bad=0, tolerance=0):
    """Estimate support bounds by the (max_bad+1)-st order statistic."""
    size = len(observations)
    if max_bad < 0 or size <= 2 * max_bad:
        raise ValueError("need more than twice the nonnegative corruption budget")
    keys = all_pairs(cycle)
    for row in observations:
        if row.keys() != keys or not all(map(isfinite, row.values())):
            raise ValueError("need complete finite pair measurements at every locus")
    cutoffs = {
        key: nsmallest(max_bad + 1, (row[key] for row in observations))[-1]
        for key in keys
    }
    return decode(cycle, cutoffs, tolerance), cutoffs


def binomial_lower_tail(loci, budget, q):
    """Probability that at most 2*budget loci fall in the target interval.

    Works with exact Fraction arguments. A common q lower bound can be used
    for every pair, then multiplied by the number of pairs and clipped at one.
    """
    if loci <= 2 * budget or budget < 0 or not 0 <= q <= 1:
        raise ValueError("invalid loci, corruption budget, or probability")
    return sum(comb(loci, j) * q**j * (1-q)**(loci-j) for j in range(2*budget+1))
