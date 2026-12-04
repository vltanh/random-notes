"""Binary tree topology, edge searches and restricted unrooted patterns."""

from heapq import nsmallest
from itertools import combinations
import re


def edge(u, v):
    return (min(u, v), max(u, v))


class Tree:
    def __init__(self, adjacent, labels):
        self.adjacent = {u: set(vs) for u, vs in adjacent.items()}
        self.labels = dict(labels)
        self.taxa = {label: u for u, label in self.labels.items()}
        if len(self.taxa) != len(self.labels):
            raise ValueError("duplicate leaf label")
        for u, adjacent in self.adjacent.items():
            if len(adjacent) != (1 if u in self.labels else 3):
                raise ValueError("expected a binary unrooted tree")
        self._distance_index = None

    @classmethod
    def star(cls, labels):
        a, b, c = labels
        return cls({0: {3}, 1: {3}, 2: {3}, 3: {0, 1, 2}},
                   {0: a, 1: b, 2: c})

    @classmethod
    def newick(cls, text):
        """Read one plain-label Newick tree; ignore lengths and internal labels."""
        tokens = re.findall(r"[^(),:;\s]+|[(),:;]", text)
        position = 0
        adjacent = {}
        labels = {}

        def subtree():
            nonlocal position
            u = len(adjacent)
            adjacent[u] = set()
            if tokens[position] == "(":
                position += 1
                while True:
                    v = subtree()
                    adjacent[u].add(v)
                    adjacent[v].add(u)
                    if tokens[position] != ",":
                        break
                    position += 1
                if tokens[position] != ")":
                    raise ValueError("expected closing Newick parenthesis")
                position += 1
                if position < len(tokens) and tokens[position] not in "),:;":
                    position += 1
            else:
                label = tokens[position]
                if label in "(),:;" or "'" in label or '"' in label:
                    raise ValueError("expected an unquoted Newick label")
                labels[u] = label
                position += 1
            if position < len(tokens) and tokens[position] == ":":
                position += 2
            return u

        try:
            root = subtree()
            if tokens[position:] not in ([], [";"]):
                raise ValueError("unexpected trailing Newick tokens")
        except IndexError as error:
            raise ValueError("incomplete Newick tree") from error
        if len(adjacent[root]) == 2:
            u, v = adjacent.pop(root)
            adjacent[u].remove(root)
            adjacent[v].remove(root)
            adjacent[u].add(v)
            adjacent[v].add(u)
        return cls(adjacent, labels)

    def edges(self):
        return [(u, v) for u, adjacent in self.adjacent.items()
                for v in adjacent if u < v]

    def insert(self, chosen, label):
        u, v = chosen
        internal = max(self.adjacent) + 1
        leaf = internal + 1
        adjacent = {i: set(neighbors) for i, neighbors in self.adjacent.items()}
        for a, b in ((u, v), (v, u)):
            adjacent[a].remove(b)
            adjacent[a].add(internal)
        adjacent[internal] = {u, v, leaf}
        adjacent[leaf] = {internal}
        return Tree(adjacent, {**self.labels, leaf: label})

    def representatives(self):
        root = min(self.adjacent)
        order, parent = traversal(self.adjacent, root)
        down = {}
        for u in reversed(order):
            down[u] = (self.labels[u] if u in self.labels else
                       min(down[v] for v in self.adjacent[u] if parent[v] == u))
        reps = {}
        for u in order:
            for v in sorted(self.adjacent[u]):
                if parent[v] == u:
                    reps[u, v] = down[v]
                    options = [reps[u, w] if parent[u] == w else down[w]
                               for w in self.adjacent[u] if w != v]
                    if u in self.labels:
                        options.append(self.labels[u])
                    reps[v, u] = min(options)
        return reps

    def distance(self, a, b):
        if self._distance_index is None:
            root = min(self.adjacent)
            order, parent = traversal(self.adjacent, root)
            depth = {root: 0}
            for u in order[1:]:
                depth[u] = depth[parent[u]] + 1
            parent[root] = root
            jumps = [parent]
            for _ in range(max(depth.values()).bit_length() - 1):
                prev = jumps[-1]
                jumps.append({u: prev[prev[u]] for u in order})
            self._distance_index = depth, jumps

        depth, jumps = self._distance_index
        u, v = self.taxa[a], self.taxa[b]
        length = depth[u] + depth[v]
        if depth[u] < depth[v]:
            u, v = v, u
        difference = depth[u] - depth[v]
        for i, jump in enumerate(jumps):
            if difference & (1 << i):
                u = jump[u]
        if u != v:
            for jump in reversed(jumps):
                if jump[u] != jump[v]:
                    u, v = jump[u], jump[v]
            u = jumps[0][u]
        return length - 2 * depth[u]

    def quartet(self, taxa):
        """Indices paired with the first leaf, encoded as 1, 2 or 3."""
        a, *other = taxa
        sums = [self.distance(a, b) +
                self.distance(other[(i + 1) % 3], other[(i + 2) % 3])
                for i, b in enumerate(other)]
        return min(range(3), key=sums.__getitem__) + 1

    def quintet(self, taxa):
        return tuple(self.quartet(part) for part in combinations(taxa, 4))

    def rooted(self, chosen):
        def component(u, parent):
            if u in self.labels:
                return self.labels[u]
            return tuple(component(v, u) for v in sorted(self.adjacent[u])
                         if v != parent)

        u, v = chosen
        return (component(u, v), component(v, u))


def traversal(adjacent, root):
    order = [root]
    parent = {root: None}
    for u in order:
        for v in adjacent[u]:
            if v not in parent:
                parent[v] = u
                order.append(v)
    return order, parent


def restrict(rooted, keep):
    if not isinstance(rooted, tuple):
        return rooted if rooted in keep else None
    left, right = [restrict(child, keep) for child in rooted]
    if left is None:
        return right
    if right is None:
        return left
    return (left, right)


def outgroup(rooted, triple):
    leaves = restrict(rooted, set(triple))
    return next(leaf for leaf in leaves if not isinstance(leaf, tuple))


def edge_search(backbone, choose_branch):
    """Return an edge using a callback that selects its centroid branch."""
    reps = backbone.representatives()
    candidates = {u: set(vs) for u, vs in backbone.adjacent.items()}
    while len(candidates) > 2:
        order, parent = traversal(candidates, min(candidates))
        size = {}
        for u in reversed(order):
            size[u] = 1 + sum(size[v] for v in candidates[u] if parent[v] == u)
        n = len(candidates)
        v = min(u for u in candidates
                if all(2 * (size[w] if parent[w] == u else n - size[u]) <= n
                       for w in candidates[u]))
        branches = {reps[v, neighbor]: neighbor
                    for neighbor in sorted(backbone.adjacent[v])}
        selected = branches[choose_branch(tuple(branches))]
        if selected not in candidates[v]:
            raise ValueError("query replies select an already excluded edge")
        component = {selected}
        stack = [selected]
        while stack:
            u = stack.pop()
            for w in candidates[u] - component - {v}:
                component.add(w)
                stack.append(w)
        component.add(v)
        candidates = {u: candidates[u] & component for u in component}
    return tuple(sorted(candidates))


def reconstruct(taxa, quartet):
    taxa = tuple(sorted(taxa))
    tree = Tree.star(taxa[:3])
    for taxon in taxa[3:]:
        def branch(reps):
            return reps[quartet((taxon, *reps)) - 1]
        tree = tree.insert(edge_search(tree, branch), taxon)
    return tree


def find_root(backbone, quintet):
    first = tuple(nsmallest(5, backbone.taxa))

    def branch(reps):
        extras = [leaf for leaf in first if leaf not in reps][:2]
        query = tuple(sorted((*reps, *extras)))
        return outgroup(quintet(query), reps)
    return edge_search(backbone, branch)


def newick(rooted):
    if isinstance(rooted, tuple):
        return "(" + ",".join(newick(child) for child in rooted) + ")"
    return str(rooted)
