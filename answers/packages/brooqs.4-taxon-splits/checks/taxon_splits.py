"""Decode taxon-index BROOQS F via thresholded split isolation indices."""
from collections import defaultdict
from functools import cmp_to_key
from itertools import combinations, combinations_with_replacement
from math import comb


def distance_from_f(f):
    n = len(f)
    if n < 4 or any(len(row) != n for row in f):
        raise ValueError("need a square F matrix with at least four leaves")
    scale = 2 * comb(n-2,2)
    return [[0 if i == j else scale - f[i][j] for j in range(n)] for i in range(n)]


def four_isolation(D, a, b, c, d):
    opposite = max(D[a][c] + D[b][d], D[a][d] + D[b][c])
    difference = opposite - D[a][b] - D[c][d]
    return difference/2 if difference > 0 else 0


def isolation(D, A, B):
    return min(four_isolation(D,a,b,c,d)
               for a,b in combinations_with_replacement(sorted(A),2)
               for c,d in combinations_with_replacement(sorted(B),2))


def incremental_splits(D, threshold):
    """All isolation indices strictly above threshold, including pendants."""
    if threshold < 0:
        raise ValueError("threshold must be nonnegative")
    n = len(D)
    if n < 2:
        return {}
    # For every bipartition keep only the side not containing leaf 0.
    initial = four_isolation(D,1,1,0,0)
    heavy = {frozenset({1}): initial} if initial > threshold else {}
    for taxon in range(2,n):
        old_labels = frozenset(range(taxon))
        shadow = {}
        for side, weight in heavy.items():
            other = old_labels - side
            for active, untouched, updated in ((side,other,side|{taxon}),
                                                (other,side,side)):
                weight_new = min(weight, min(
                    four_isolation(D,taxon,a,c,d)
                    for a in active | {taxon}
                    for c,d in combinations_with_replacement(sorted(untouched),2)
                ))
                if weight_new > threshold:
                    shadow[updated] = weight_new
        newest = frozenset({taxon})
        new_weight = min(four_isolation(D,taxon,taxon,c,d)
                         for c,d in combinations_with_replacement(range(taxon),2))
        if new_weight > threshold:
            shadow[newest] = new_weight
        heavy = shadow
    return heavy


def incompatible(A, B, taxa):
    return bool(A & B and A - B and B - A and taxa - (A | B))


def split_components(splits, taxa):
    """Separate cut splits from the connected incompatibility classes."""
    graph = {s: set() for s in splits}
    for A,B in combinations(graph,2):
        if incompatible(A,B,taxa):
            graph[A].add(B)
            graph[B].add(A)
    cuts = {s for s in graph if not graph[s]}
    unseen = set(graph) - cuts
    components = []
    while unseen:
        stack = [unseen.pop()]
        component = []
        while stack:
            s = stack.pop()
            component.append(s)
            fresh = graph[s] & unseen
            stack.extend(fresh)
            unseen.difference_update(fresh)
        components.append(tuple(component))
    return cuts, components


def induced_types(quartet, cyclic_splits):
    """Possible partners of the smallest index on 2|2 restrictions."""
    q = frozenset(quartet)
    first = min(q)
    pairs = []
    for side in cyclic_splits:
        chosen = q & side
        if len(chosen) == 2:
            with_first = chosen if first in chosen else q - chosen
            pairs.append(next(iter(with_first - {first})))
    return frozenset(pairs)


def restore_cycle(cyclic_splits, taxa):
    """Recover the circular component order from a cycle's split class."""
    grouped = defaultdict(set)
    for taxon in taxa:
        group = tuple(taxon in s for s in cyclic_splits)
        grouped[group].add(taxon)
    groups = sorted(map(frozenset, grouped.values()), key=min)
    m = len(groups)
    if m < 4:
        raise ValueError("incompatibility component has too few blocks")
    block_splits = [{i for i,g in enumerate(groups) if min(g) in s} for s in cyclic_splits]
    if m == 4:
        possible = induced_types((0,1,2,3),block_splits)
        if len(possible) != 2:
            raise ValueError("need two parental quartet types")
        opposite = next(iter({1,2,3}-possible))
        a,b = sorted(possible)
        return tuple(groups[x] for x in (0,a,opposite,b)), None

    hybrid_set = set(range(m))
    for q in combinations(range(m),4):
        possible = induced_types(q,block_splits)
        if len(possible) not in (1,2):
            raise ValueError("not a level-one cycle split class")
        if len(possible) == 2:
            hybrid_set.intersection_update(q)
    if len(hybrid_set) != 1:
        raise ValueError("hybrid block is ambiguous")
    h = next(iter(hybrid_set))
    ordinary = set(range(m)) - {h}
    middles = {}
    for a,b,c in combinations(sorted(ordinary),3):
        q = sorted((h,a,b,c))
        complement = set(q[1:]) - induced_types(q,block_splits)
        if len(complement) != 1:
            raise ValueError("the hybrid quartet has no unique crossing")
        mate = next(iter(complement))
        crossing_pair = {q[0],mate}
        own_pair = crossing_pair if h in crossing_pair else set(q)-crossing_pair
        middles[a,b,c] = next(iter(own_pair - {h}))
    ends = ordinary - set(middles.values())
    if len(ends) != 2:
        raise ValueError("not a circular path")
    e = min(ends)

    def compare(a,b):
        return -1 if middles[tuple(sorted((e,a,b)))] == a else 1

    path = [e, *sorted(ordinary-{e}, key=cmp_to_key(compare))]
    pos = {v: i for i,v in enumerate(path)}
    if any(sorted(triple,key=pos.get)[1] != mid for triple,mid in middles.items()):
        raise ValueError("incompatible betweenness")
    return tuple(groups[x] for x in (h,*path)), groups[h]


def decode_f(f, threshold):
    """Return the cut-split system and ordered component blocks of each cycle."""
    D = distance_from_f(f)
    labels = frozenset(range(len(f)))
    splits = incremental_splits(D, threshold)
    internal = {s for s in splits if 1 < len(s) < len(labels)-1}
    cuts, cycle_splits = split_components(internal,labels)
    return cuts, [restore_cycle(c,labels) for c in cycle_splits]


def spectral_partition(f):
    """Numerical leading centered F eigenvector and its sign partition."""
    import numpy as np

    matrix = np.array(f, dtype=float)
    n = len(matrix)
    basis = np.zeros((n,n-1))
    for j in range(1,n):
        scale = (j*(j+1))**0.5
        basis[:j,j-1] = 1/scale
        basis[j,j-1] = -j/scale
    eigenvalues, vectors = np.linalg.eigh(basis.T @ matrix @ basis)
    direction = basis @ vectors[:,-1]
    return frozenset(np.flatnonzero(direction > 0).tolist()), eigenvalues[-1]-eigenvalues[-2]
