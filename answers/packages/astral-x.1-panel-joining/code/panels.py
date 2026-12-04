"""Enumerate full split hypotheses from pairs of complementary taxon panels."""

from collections import defaultdict
from heapq import heapify, heappop, heappush
from itertools import combinations, islice


def overlap_index(splits, present, overlap):
    """Orient on one shared taxon, and group by the exact shared-side mask."""
    anchor = overlap & -overlap
    bins = defaultdict(list)
    for side, frequency in splits.items():
        oriented = side if side & anchor else present ^ side
        key = oriented & overlap
        if key != overlap:
            bins[key].append((oriented, frequency))
    return bins


def pair_candidates(left, left_mask, right, right_mask, full, ranked=True):
    """Yield two-sided-overlap glues, optionally by descending support product."""
    if left_mask | right_mask != full:
        raise ValueError("panel pair does not cover the full leaf set")
    overlap = left_mask & right_mask
    if overlap.bit_count() < 2:
        return
    a = overlap_index(left, left_mask, overlap)
    b = overlap_index(right, right_mask, overlap)
    keys = a.keys() & b.keys()
    if not ranked:
        for key in keys:
            for x, p in a[key]:
                for y, q in b[key]:
                    yield x | y, p * q
        return

    bins = {}
    heap = []

    def enqueue(key, i, j):
        x, y = bins[key]
        if i < len(x) and j < len(y):
            heappush(heap, (-x[i][1] * y[j][1], key, i, j))

    for key in keys:
        bins[key] = (sorted(a[key], key=lambda row: (-row[1], row[0])),
                     sorted(b[key], key=lambda row: (-row[1], row[0])))
        x, y = bins[key]
        heap.append((-x[0][1] * y[0][1], key, 0, 0))
    heapify(heap)

    while heap:
        neg_support, key, i, j = heappop(heap)
        x, y = bins[key]
        joined = x[i][0] | y[j][0]
        yield joined, -neg_support
        enqueue(key, i, j + 1)
        if j == 0:
            enqueue(key, i + 1, 0)


def joined_clusters(panels, full, budget=None):
    """Add at most budget proposals per pair, along with their complements."""
    proposals = set()
    for a, b in combinations(sorted(set(panels) - {full}), 2):
        if a | b != full:
            continue
        stream = pair_candidates(panels[a], a, panels[b], b, full, ranked=budget is not None)
        for side, _ in islice(stream, budget):
            proposals.update((side, full ^ side))
    return proposals
