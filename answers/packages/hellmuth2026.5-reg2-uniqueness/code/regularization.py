"""Determine 2-regularization from exact triple-like LCA comparisons."""
from functools import cache
from itertools import combinations


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit
        bits ^= bit


def subset(a, b):
    return a & ~b == 0


def sparse_rows(rows):
    """Sparse comparisons of a closed system of defined-pair LCA masks."""
    return {(p, q) for q, target in rows.items() for p in rows
            if (p & q).bit_count() == 1 and subset(p, target)}


def closure_under(seeds):
    """Compile implications with a two-leaf premise and a mask conclusion."""
    indexed = tuple(seeds.items())
    by_leaf = {}
    for i, (anchor, _) in enumerate(indexed):
        for leaf in members(anchor):
            by_leaf.setdefault(leaf, []).append(i)

    def close(seed):
        active = seed
        queue = list(members(seed))
        prerequisites = [2] * len(indexed)
        for leaf in queue:
            for i in by_leaf.get(leaf, ()):
                prerequisites[i] -= 1
                if prerequisites[i] == 0:
                    conclusion = indexed[i][1]
                    queue.extend(members(conclusion & ~active))
                    active |= conclusion
        return active

    return close


def close_rows(seeds):
    """Least cluster system containing the seeds on this fixed support."""
    close = closure_under(seeds)
    return {target: close(seed) for target, seed in seeds.items()}


class Observation:
    def __init__(self, leaves, comparisons):
        self.leaves = tuple(leaves)
        if not self.leaves or not all(isinstance(x, str) and x for x in self.leaves):
            raise ValueError("the leaf set must contain named leaves")
        self.bits = {x: 1 << i for i, x in enumerate(self.leaves)}
        if len(self.bits) != len(self.leaves):
            raise ValueError("duplicate leaf labels")
        self.pairs = tuple(a | b for a, b in combinations(self.bits.values(), 2))
        self.sparse = set()
        for source, target in comparisons:
            p, q = self.pair_mask(source), self.pair_mask(target)
            if (p & q).bit_count() != 1:
                raise ValueError("a sparse comparison must use distinct pairs with one shared leaf")
            self.sparse.add((p, q))

    def pair_mask(self, pair):
        if len(pair) != 2 or len(set(pair)) != 2 or any(x not in self.bits for x in pair):
            raise ValueError("each pair must contain two distinct named leaves")
        return self.bits[pair[0]] | self.bits[pair[1]]

    def labels(self, mask):
        return [leaf for leaf, bit in self.bits.items() if bit & mask]

    def least(self):
        seeds = {pair: pair for comparison in self.sparse for pair in comparison}
        for p, q in self.sparse:
            seeds[q] |= p
        return close_rows(seeds)

    def alternatives(self, least):
        """Yield each feasible single support or single membership alteration."""
        for pair in self.pairs:
            if pair in least:
                continue
            blocked = any((pair & q).bit_count() == 1 and subset(pair, mask)
                          for q, mask in least.items())
            if not blocked:
                yield ("support", pair, None), {**least, pair: pair}

        old_close = closure_under(least)
        forbidden_incoming = {
            q: [p for p in least if (p & q).bit_count() == 1 and (p, q) not in self.sparse]
            for q in least
        }

        @cache
        def expansion(target, leaf):
            expanded = old_close(least[target] | leaf)
            feasible = not any(subset(p, expanded) for p in forbidden_incoming[target])
            return expanded, feasible

        full = (1 << len(self.leaves)) - 1
        for q, initial in sorted(least.items()):
            containing_q = [p for p, mask in least.items() if subset(q, mask)]
            for leaf in members(full & ~initial):
                changed = {}
                for p in containing_q:
                    if least[p] & leaf:
                        continue
                    expanded, feasible = expansion(p, leaf)
                    if not feasible:
                        break
                    changed[p] = expanded
                else:
                    yield ("membership", q, leaf), {**least, **changed}

    def cluster_family(self, rows):
        return frozenset(set(self.bits.values()) | set(rows.values()))

    def cluster_graph(self, rows, reduced):
        ordered_leaves = list(self.bits.values())
        internal = sorted(self.cluster_family(rows) - set(ordered_leaves))
        cluster_ids = {mask: i for i, mask in enumerate(ordered_leaves + internal)}
        edges = {(parent, child) for a, parent in cluster_ids.items()
                 for b, child in cluster_ids.items() if a != b and subset(b, a)}
        if reduced:
            below = [0] * len(cluster_ids)
            above = [0] * len(cluster_ids)
            for parent, child in edges:
                below[parent] |= 1 << child
                above[child] |= 1 << parent
            edges = {(parent, child) for parent, child in edges
                     if not (below[parent] & above[child])}
        return cluster_ids, edges

    def reg2(self, rows):
        cluster_ids, edges = self.cluster_graph(rows, reduced=True)
        return {"vertices": list(cluster_ids.values()), "edges": sorted(edges),
                "leaf_labels": dict(enumerate(self.leaves))}

    def realize(self, rows, rooted=False):
        """Exact DAG witness, including two competing LCAs per unsupported pair."""
        cluster_ids, edges = self.cluster_graph(rows, reduced=False)
        vertices = list(cluster_ids.values())

        for pair in self.pairs:
            if pair in rows:
                continue
            possible_ancestors = [node for cluster, node in cluster_ids.items() if subset(pair, cluster)]
            for _ in range(2):
                gadget = len(vertices)
                vertices.append(gadget)
                edges.update((ancestor, gadget) for ancestor in possible_ancestors)
                edges.update((gadget, cluster_ids[leaf]) for leaf in members(pair))

        if rooted:
            children = {child for _, child in edges}
            roots = set(vertices) - children
            if len(roots) > 1:
                node = len(vertices)
                vertices.append(node)
                edges.update((node, root) for root in roots)

        return {"vertices": vertices, "edges": sorted(edges),
                "leaf_labels": {i: leaf for i, leaf in enumerate(self.leaves)}}

    def analyze(self):
        least = self.least()
        if sparse_rows(least) != self.sparse:
            return {"status": "inconsistent", "forced_unobserved": [
                [self.labels(p), self.labels(q)] for p, q in sorted(sparse_rows(least) - self.sparse)]}

        result = {"status": "unique",
                  "regularization_clusters": [self.labels(c) for c in sorted(self.cluster_family(least))],
                  "regularization": self.reg2(least),
                  "realization": self.realize(least)}
        next_choice = next(self.alternatives(least), None)
        if next_choice is not None:
            (kind, pair, leaf), other = next_choice
            result.update({
                "status": "ambiguous",
                "difference": {"kind": kind, "pair": self.labels(pair),
                               "added_leaf": None if leaf is None else self.labels(leaf)[0]},
                "alternative_clusters": [self.labels(c) for c in sorted(self.cluster_family(other))],
                "alternative_regularization": self.reg2(other),
                "alternative_realization": self.realize(other),
            })
        return result
