"""Represent weighted rooted triples by a binary normal network."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from math import comb, isqrt, lcm, perm
from pathlib import Path


@dataclass
class Template:
    arcs: dict
    pairs: list
    kinds: list
    slots: list
    right: dict
    bound: int
    alternative: list | None = None

    def certified(self, a, b, c):
        if a == b or a == c or b == c:
            return False
        ab = self.pairs[a][b]
        if ab > self.pairs[a][c] and ab > self.pairs[b][c]:
            return True
        if self.alternative is not None:
            other = self.alternative
            return other[a][b] > other[a][c] and other[a][b] > other[b][c]
        i, j, k = self.slots[a], self.slots[b], self.slots[c]
        if i < 0 or j < 0 or k < 0 or i == j or i == k or j == k:
            return False
        aa, bb, cc = self.kinds[a], self.kinds[b], self.kinds[c]
        if aa != bb or aa != cc:
            return True
        return aa == 1 and max(i, j) < k


def balanced(total, s):
    q, r = divmod(total, s)
    return [q + (i < r) for i in range(s)]


def count_distinct_pairs(sizes):
    total = sum(sizes)
    return (total * total - sum(a * a for a in sizes)) // 2


def count_distinct_triples(sizes):
    total = sum(sizes)
    cubes = sum(a ** 3 for a in sizes)
    squares = sum(a * a for a in sizes)
    return (total ** 3 - 3 * total * squares + 2 * cubes) // 6


def ladder_count(n, early, late):
    cross = count_distinct_pairs(early) * sum(late) + sum(early) * count_distinct_pairs(late)
    return comb(n, 3) + count_distinct_triples(late) + 2 * cross


def balanced_symmetric_sums(total, s):
    q, r = divmod(total, s)
    square_sum = (s - r) * q * q + r * (q + 1) ** 2
    cube_sum = (s - r) * q ** 3 + r * (q + 1) ** 3
    e2 = (total * total - square_sum) // 2
    e3 = (total ** 3 - 3 * total * square_sum + 2 * cube_sum) // 6
    return e2, e3


def choose_slots(n, cap=None):
    """Scan all guard-feasible ladder sizes and keep the largest certificate count."""
    best = comb(n, 3)
    chosen = None
    last = n // 3 if cap is None else min(n // 3, (cap - 1) // 2)
    for s in range(1, last + 1):
        bulk = n - (s + 3)
        first = isqrt(2 * bulk * bulk) - bulk
        second = bulk - first
        if min(first, second) < s:
            continue
        early_pairs, _ = balanced_symmetric_sums(first, s)
        late_pairs, late_triples = balanced_symmetric_sums(second, s)
        count = comb(n, 3) + late_triples + 2 * (early_pairs * second + first * late_pairs)
        if count > best:
            best, chosen = count, (first, second, s)
    if chosen is None:
        return [], []
    first, second, s = chosen
    return balanced(first, s), balanced(second, s)


def pair_depths(graph, n, right):
    pre = {}
    for parent, children in graph.items():
        for child in children:
            if child not in right or right[child] == parent:
                pre[child] = parent
    paths = []
    for leaf in range(n):
        path = [leaf]
        while path[-1] in pre:
            path.append(pre[path[-1]])
        paths.append(tuple(reversed(path)))
    depth = [[0] * n for _ in range(n)]
    for i, p in enumerate(paths):
        for j in range(i):
            shared = 0
            for a, b in zip(p, paths[j]):
                if a != b:
                    break
                shared += 1
            depth[i][j] = depth[j][i] = shared
    return depth


def caterpillar(n):
    arcs = {i: [] for i in range(n)}
    subtree = 0
    for i in range(1, n):
        arcs[-i] = [subtree, i]
        subtree = -i
    return Template(arcs, pair_depths(arcs, n, {}), [-1] * n, [-1] * n, {}, comb(n, 3))


def single_gall(n, bottom):
    """Put bottom leaves below a normal one-reticulation gall."""
    outside = n - bottom
    root, hybrid = -1, -2
    arcs = {i: [] for i in range(n)}
    arcs[root] = []
    next_vertex = -3

    def arm(labels):
        nonlocal next_vertex
        u = root
        for leaf in labels:
            arcs[u].append(next_vertex)
            arcs[next_vertex] = [leaf]
            u = next_vertex
            next_vertex -= 1
        arcs[u].append(hybrid)
        return u

    a = arm(range(outside // 2))
    b = arm(range(outside // 2, outside))
    tree = outside
    for leaf in range(outside + 1, n):
        arcs[next_vertex] = [tree, leaf]
        tree = next_vertex
        next_vertex -= 1
    arcs[hybrid] = [tree]
    right = {hybrid: b}
    return Template(arcs, pair_depths(arcs, n, right), [-1] * n, [-1] * n,
                    right, comb(n, 3) + bottom * comb(outside, 2),
                    pair_depths(arcs, n, {hybrid: a}))


def ladder(early, late):
    s = len(early)
    if not s or len(late) != s or min(*early, *late) < 1:
        raise ValueError('use two equally long, nonempty lists of positive slot sizes')
    n = sum(early) + sum(late) + s + 3
    root = -1
    left = [-i - 2 for i in range(2 * s)]
    spine = [-i - 2 * s - 2 for i in range(2 * s + 1)]
    next_vertex = min(spine) - 1
    arcs = {v: [] for v in range(n)}
    arcs.update({v: [] for v in [root, *left, *spine]})
    kinds = []
    slots = []

    def attach(u, v, size, kind=-1, slot=-1):
        nonlocal next_vertex
        for _ in range(size):
            leaf = len(kinds)
            kinds.append(kind)
            slots.append(slot)
            arcs[u].append(next_vertex)
            arcs[next_vertex] = [leaf]
            u = next_vertex
            next_vertex -= 1
        arcs[u].append(v)
        return u

    attach(root, left[0], 0)
    right = {spine[0]: attach(root, spine[0], 1)}
    for i in range(2 * s):
        if i + 1 < 2 * s:
            attach(left[i], left[i + 1], 0)
        attach(left[i], spine[i], early[i] if i < s else 0,
               0 if i < s else -1, i if i < s else -1)
        right[spine[i + 1]] = attach(
            spine[i], spine[i + 1], late[i - s] if i >= s else 1,
            1 if i >= s else -1, i if i >= s else -1,
        )
    attach(left[-1], spine[-1], 1)
    arcs[spine[-1]].append(len(kinds))
    kinds.append(-1)
    slots.append(-1)
    assert len(kinds) == n
    return Template(arcs, pair_depths(arcs, n, right), kinds, slots, right,
                    ladder_count(n, early, late))


def problem_weights(n, rows):
    weights = {}
    for a, b, c, raw in rows:
        if len({a, b, c}) != 3 or any(type(t) is not int or not 0 <= t < n for t in (a, b, c)):
            raise ValueError('a row must use distinct labels from range(taxa)')
        if isinstance(raw, float):
            raise ValueError('use integer weights or rational strings')
        weight = Fraction(raw)
        if weight < 0:
            raise ValueError('weights must be nonnegative')
        row = (min(a, b), max(a, b), c)
        weights[row] = weights.get(row, 0) + weight
    unit = lcm(*(w.denominator for w in weights.values()))
    return {row: int(w * unit) for row, w in weights.items() if w}, unit


def count_fixed(fixed, pair, out, one_pair, one_out, none, certified):
    a, b, c = fixed
    if a >= 0:
        if b >= 0:
            return pair[a][b] if c < 0 else int(certified(a, b, c))
        return one_pair[a] if c < 0 else out[a][c]
    if b >= 0:
        return one_pair[b] if c < 0 else out[b][c]
    return none if c < 0 else one_out[c]


def relabel(template, weights):
    """Conditional-expectation relabelling with O(n^2) count table storage."""
    n = len(template.kinds)
    if not weights:
        return list(range(n))
    certified = template.certified
    pair = [[0] * n for _ in range(n)]
    out = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(n):
                if certified(a, b, c):
                    pair[a][b] += 1
                    out[a][c] += 1
                    out[b][c] += 1
            pair[b][a] = pair[a][b]

    pos = [-1] * n
    remaining = list(range(n))
    for fixed_slot in range(n):
        free_slots = range(fixed_slot + 1, n)
        u = len(free_slots)
        for a in range(n):
            for b in range(a + 1, n):
                if certified(a, b, fixed_slot):
                    pair[a][b] -= 1
                    pair[b][a] -= 1
        for a in range(n):
            for c in range(n):
                if certified(a, fixed_slot, c):
                    out[a][c] -= 1
        one_pair = [sum(pair[i][j] for j in free_slots) for i in range(n)]
        one_out = [sum(out[j][i] for j in free_slots) for i in range(n)]
        none = sum(one_pair[j] for j in free_slots)
        scale = perm(u, min(3, u))
        multiplier = [scale // perm(u, h) if h <= u else 0 for h in range(4)]
        gains = [0] * n
        for row, weight in weights.items():
            fixed = [pos[x] for x in row]
            unfixed = [i for i in range(3) if fixed[i] < 0]
            h = len(unfixed)
            if h == 0:
                continue
            before = multiplier[h] * count_fixed(
                fixed, pair, out, one_pair, one_out, none, certified)
            for i in unfixed:
                fixed[i] = fixed_slot
                after = multiplier[h - 1] * count_fixed(
                    fixed, pair, out, one_pair, one_out, none, certified)
                gains[row[i]] += weight * (after - before)
                fixed[i] = -1
        taxon = max(remaining, key=lambda t: (gains[t], -t))
        pos[taxon] = fixed_slot
        remaining.remove(taxon)
    return pos


def fit(n, rows, cap=None):
    if type(n) is not int or n < 1:
        raise ValueError('taxa must be a positive integer')
    if cap is not None and (type(cap) is not int or cap < 0):
        raise ValueError('cap must be a nonnegative integer')
    weights, unit = problem_weights(n, rows)
    early, late = choose_slots(n, cap)
    template = ladder(early, late) if early else caterpillar(n)
    if n >= 3 and cap != 0:
        bottom = max(range(1, n - 1), key=lambda b: b * comb(n - b, 2))
        if comb(n, 3) + bottom * comb(n - bottom, 2) > template.bound:
            template = single_gall(n, bottom)
    pos = relabel(template, weights)
    label = {slot: taxon for taxon, slot in enumerate(pos)}
    graph = {label.get(u, u): [label.get(v, v) for v in children]
             for u, children in template.arcs.items()}
    score = sum(w for (a, b, c), w in weights.items()
                if template.certified(pos[a], pos[b], pos[c]))
    ratio = Fraction(template.bound, 3 * comb(n, 3)) if n >= 3 else Fraction(1)
    assert score >= sum(weights.values()) * ratio
    return {'children': graph, 'reticulations': len(template.right),
            'certified_weight': str(Fraction(score, unit)),
            'input_weight': str(Fraction(sum(weights.values()), unit)),
            'guaranteed_ratio': str(ratio)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--cap', type=int)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    print(json.dumps(fit(data['taxa'], data['triples'], cap=args.cap), sort_keys=True))
