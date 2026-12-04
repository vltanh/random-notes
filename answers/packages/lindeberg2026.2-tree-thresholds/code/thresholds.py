"""Iterative threshold closure for rooted-tree LCA constraints."""
from collections import defaultdict
from itertools import combinations, product


def pair(x, y):
    return min(x, y), max(x, y)


def components_from_reach(relation):
    """Label strongly connected components by two iterative DFS passes."""
    outgoing, incoming = defaultdict(set), defaultdict(set)
    for p, q in relation:
        outgoing[p].add(q)
        outgoing[q]
        incoming[q].add(p)
    visited, finish_order = set(), []
    for seed in outgoing:
        stack = [(seed, False)]
        while stack:
            vertex, finishing = stack.pop()
            if finishing:
                finish_order.append(vertex)
            elif vertex not in visited:
                visited.add(vertex)
                stack.append((vertex, True))
                stack.extend((target, False) for target in outgoing[vertex]
                             if target not in visited)

    component = {}
    for seed in reversed(finish_order):
        if seed in component:
            continue
        queue, component[seed] = [seed], seed
        for vertex in queue:
            for target in incoming.get(vertex, ()):
                if target not in component:
                    component[target] = seed
                    queue.append(target)
    return component


def requirements(relation, incomparable, comparable):
    """Compile pair constraints to relative distance inequalities."""
    raw = components_from_reach(relation)
    weak, strict = set(), set()
    for p, q in relation:
        for a, b in product(p, q):
            weak.add((pair(a, b), q))
        if raw[p] == raw[q]:
            weak.add((q, p))
        else:
            strict.add((p, q))
    for p, q in incomparable:
        for a, b in product(p, q):
            strict.update({(p, pair(a, b)), (q, pair(a, b))})
    return weak, strict, comparable


def atom(p, t, height):
    """Return a proposition, or a constant above/below the active domain."""
    if t < 0 or (t == 0 and p[0] != p[1]):
        return False
    if p[0] == p[1] or t >= height:
        return True
    return p, t


class Layer:
    """A threshold equivalence relation, merging via explicit member lists."""

    def __init__(self, n):
        self.owner = list(range(n))
        self.members = [[i] for i in range(n)]

    def join(self, a, b):
        x, y = self.owner[a], self.owner[b]
        if x == y:
            return
        if len(self.members[x]) < len(self.members[y]):
            x, y = y, x
        left, right = self.members[x], self.members[y]
        for j in right:
            self.owner[j] = x
        yield from (pair(i, j) for i, j in product(left, right))
        left.extend(right)
        right.clear()


def saturated_distances(n, height, relation, incomparable=(), comparable=()):
    """Return the greatest feasible bounded ultrametric, or None."""
    if n < 1 or height < 0:
        raise ValueError("positive leaf count and nonnegative height required")
    if height == 0 and n > 1:
        return None
    weak, strict, unspecified = requirements(relation, incomparable, comparable)
    watchers, clauses, pending = defaultdict(list), [], []

    def add_rule(conditions, conclusion):
        if False in conditions or conclusion is True:
            return
        keys = set(conditions) - {True}
        if not keys:
            pending.append(conclusion)
            return
        index = len(clauses)
        clauses.append([len(keys), conclusion])
        for p in keys:
            watchers[p].append(index)

    pairs = list(combinations(range(n), 2))
    for t in range(height + 1):
        for p, q in weak:
            add_rule([atom(q, t, height)], atom(p, t, height))
        for p, q in strict:
            add_rule([atom(q, t, height)], atom(p, t - 1, height))
        for p, q in unspecified:
            for a, b in product(p, q):
                add_rule([atom(p, t, height), atom(q, t, height)],
                         atom(pair(a, b), t, height))
        if 1 <= t < height - 1:
            for p in pairs:
                add_rule([atom(p, t, height)], atom(p, t + 1, height))

    layers = {t: Layer(n) for t in range(1, height)}
    distances = {p: height for p in pairs}
    distances.update(((i, i), 0) for i in range(n))
    for event in pending:
        if event is False:
            return None
        p, t = event
        for q in layers[t].join(*p):
            distances[q] = min(distances[q], t)
            for index in watchers.get((q, t), ()):
                clauses[index][0] -= 1
                if clauses[index][0] == 0:
                    pending.append(clauses[index][1])
    return distances


def minimum_height_distances(n, relation, incomparable=(), comparable=()):
    """Solve once at n-1, then translate all proper pair distances."""
    distance = saturated_distances(n, n - 1, relation, incomparable, comparable)
    if distance is None or n == 1:
        return distance
    shift = min(d for p, d in distance.items() if p[0] != p[1]) - 1
    return {p: d - shift if p[0] != p[1] else 0 for p, d in distance.items()}


def cluster_tree(leaves, distance):
    """Return the hierarchy of LCA vertex clusters and their ranked heights."""
    # For each accepted pair, its ball at its first merge level is its LCA.
    n = len(leaves)
    heights = sorted({value for value in distance.values()})
    merge_edges = defaultdict(list)
    for p, h in distance.items():
        merge_edges[h].append(p)
    layer = Layer(n)
    nodes = {frozenset({i}): 0 for i in range(n)}
    for h in heights:
        for p in merge_edges[h]:
            for _ in layer.join(*p):
                pass
        for block in layer.members:
            if block:
                nodes.setdefault(frozenset(block), h)

    return [{"leaves": [leaves[i] for i in sorted(c)], "height": h}
            for c, h in sorted(nodes.items(), key=lambda entry: (len(entry[0]), sorted(entry[0])))]
