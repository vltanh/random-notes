"""Exact sampled quartet optimization and a witness for the template bound."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from random import Random
from statistics import median


def canonical_split(a, b, c, d):
    """Canonical unordered pairing of four distinct labels."""
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def tree_distances(graph, leaves):
    result = {}
    for leaf in leaves:
        walk = [(leaf, None, 0)]
        distances = {}
        for vertex, parent, length in walk:
            distances[vertex] = length
            walk.extend((neighbor, vertex, length + 1)
                        for neighbor in graph[vertex] if neighbor != parent)
        result[leaf] = distances
    return result


def displayed(distances, quartet):
    a, b, c, d = sorted(quartet)
    pairings = ((a, b, c, d), (a, c, b, d), (a, d, b, c))
    a, b, c, d = min(pairings, key=lambda p: distances[p[0]][p[1]] +
                                           distances[p[2]][p[3]])
    return canonical_split(a, b, c, d)


def template_groups(graph, leaves, b):
    """Group an unrooted binary tree using a positive integer size b."""
    root = next(iter(graph))
    visits = [(root, None)]
    parent = {root: None}
    for vertex, previous in visits:
        for child in graph[vertex] - {previous}:
            parent[child] = vertex
            visits.append((child, vertex))
    counts = dict.fromkeys(graph, 0)
    marks = set()
    for vertex, previous in reversed(visits):
        counts[vertex] += int(vertex in leaves)
        if counts[vertex] > b:
            marks.add(vertex)
        elif previous is not None:
            counts[previous] += counts[vertex]
    if not marks:
        return (frozenset(leaves),)

    needed = set(marks)
    scaffold = set()
    start = next(iter(marks))
    walk = [(start, None)]
    for vertex, previous in walk:
        walk.extend((child, vertex) for child in graph[vertex] - {previous})
    for vertex, previous in reversed(walk):
        if vertex in needed:
            scaffold.add(vertex)
            needed.add(previous)

    inner = {v: graph[v] & scaffold for v in scaffold}
    distinguished = marks | {v for v in inner if len(inner[v]) != 2}
    components = {}
    for vertex in scaffold:
        attached = []
        for neighbor in graph[vertex] - scaffold:
            subtree = [(neighbor, vertex)]
            for child, previous in subtree:
                subtree.extend((downstream, child)
                               for downstream in graph[child] - {previous})
            attached.append(frozenset(child for child, _ in subtree if child in leaves))
        components[vertex] = attached

    groups = [frozenset({leaf}) for leaf in sorted(leaves & scaffold)]
    traversed = set()
    for node in sorted(distinguished):
        groups.extend(components[node])
        for neighbor in sorted(inner[node]):
            if (node, neighbor) in traversed:
                continue
            prior, current = node, neighbor
            group = set()
            while current not in distinguished:
                dangling, = components[current]
                group.update(dangling)
                if len(group) >= b:
                    groups.append(frozenset(group))
                    group.clear()
                next_node, = inner[current] - {prior}
                prior, current = current, next_node
            traversed.add((current, prior))
            if group:
                groups.append(frozenset(group))
    return tuple(groups)


def subset_optimum(size, split_votes):
    """Return maximum unnormalized reward using a rooted-subset recurrence.

    Each vote is ((a,b),(c,d)) on labels 0,...,size-1. Missing votes add zero.
    """
    full = (1 << size) - 1
    votes = [((1 << a) | (1 << b), (1 << c) | (1 << d))
             for (a, b), (c, d) in split_votes]

    def local_reward(a, b, exterior):
        score = 0
        for left, right in votes:
            if left & a == left:
                score += (right & b == right or bool(right & b and right & exterior))
            elif left & b == left:
                score += (right & a == right or bool(right & a and right & exterior))
            elif right & a == right:
                score += bool(left & b and left & exterior)
            elif right & b == right:
                score += bool(left & a and left & exterior)
        return score

    best = [0] * (full + 1)
    for subset in range(1, full + 1):
        fixed = subset & -subset
        free = subset ^ fixed
        a = (free - 1) & free
        while a != free:
            left = a | fixed
            right = subset ^ left
            result = best[left] + best[right] + local_reward(left, right, full ^ subset)
            best[subset] = max(best[subset], result)
            if a == 0:
                break
            a = (a - 1) & free
    return best[full]


def sample_agreement(draws, oracle, cache):
    votes = []
    for positions in combinations(range(len(draws)), 4):
        labels = tuple(draws[i] for i in positions)
        if len(set(labels)) < 4:
            continue
        quartet = tuple(sorted(labels))
        if quartet not in cache:
            cache[quartet] = oracle(quartet)
        (a, b), (c, d) = cache[quartet]
        position = dict(zip(labels, positions))
        votes.append(canonical_split(position[a], position[b], position[c], position[d]))
    return Fraction(subset_optimum(len(draws), votes), comb(len(draws), 4))


def alpha(n):
    return Fraction(prod(n-i for i in range(4)), n**4)


def estimate_distance(taxa, oracle, sample_size, repetitions=1, seed=None):
    """Median estimator with a caller-selected sample count and confidence rounds."""
    taxa = tuple(taxa)
    if len(taxa) < 4 or sample_size < 4 or repetitions < 1 or repetitions % 2 == 0:
        raise ValueError("need four taxa, sample size at least four, and odd repetitions")
    if len(set(taxa)) != len(taxa):
        raise ValueError("input taxon labels must be distinct")
    cache = {}
    if len(taxa) <= sample_size:
        return 1 - sample_agreement(taxa, oracle, cache)
    rand = Random(seed)
    all_draws = [rand.choices(taxa, k=sample_size) for _ in range(repetitions)]
    normalizer = alpha(len(taxa))
    values = [1 - sample_agreement(draws, oracle, cache) / normalizer for draws in all_draws]
    return min(Fraction(1), max(Fraction(0), median(values)))
