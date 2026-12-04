"""An extended path-count multiset and constructive orchard decoding."""

from collections import Counter
from dataclasses import dataclass
from itertools import permutations


@dataclass(frozen=True)
class Row:
    leaves: tuple
    retic_paths: int
    weighted_paths: int
    root_child: bool

    def signature(self):
        return self.leaves, self.retic_paths


def parents(graph):
    incoming = {v: [] for v in graph}
    for v, children in graph.items():
        for u in children:
            incoming[u].append(v)
    return incoming


def encode(graph, labels):
    """Return row multiset, independent of vertex names outside the labels."""
    incoming = parents(graph)
    root, = (v for v, inc in incoming.items() if not inc)
    order = [root]
    remaining = {v: len(inc) for v, inc in incoming.items()}
    for v in order:
        for u in graph[v]:
            remaining[u] -= 1
            if remaining[u] == 0:
                order.append(u)
    if len(order) != len(graph):
        raise ValueError("input must be acyclic and have one root")
    rows = {}
    for v in reversed(order):
        if not graph[v]:
            rows[v] = Row(tuple(int(v == a) for a in labels), 0, 0, v in graph[root])
            continue
        children = [rows[u] for u in graph[v]]
        degree = len(incoming[v])
        rows[v] = Row(tuple(map(sum, zip(*(r.leaves for r in children)))),
                      int(degree >= 2) + sum(r.retic_paths for r in children),
                      max(0, degree - 1) + sum(r.weighted_paths for r in children),
                      v in graph[root])
    return Counter(rows.values())


@dataclass(frozen=True)
class Move:
    first: object
    second: object
    root_tail: bool
    root_arity: int
    degree: int  # zero for an ordinary cherry; otherwise the old reticulation indegree


class Representation:
    def __init__(self, rows, labels):
        self.rows = rows
        self.labels = tuple(labels)
        self.index = {label: i for i, label in enumerate(labels)}
        self.signatures = {row.signature(): row for row in rows}
        self.root = max(rows, key=lambda row: sum(row.leaves))
        self.arity = sum(n for row, n in rows.items() if row.root_child)

    def lookup(self, labels, r):
        present = set(labels)
        signature = tuple(int(a in present) for a in self.labels), r
        return self.signatures.get(signature)

    def locate(self, b, a):
        """Return the recognized move and its unique vertex rows, or None."""
        la, lb = self.lookup((a,), 0), self.lookup((b,), 0)
        candidate = self.lookup((a, b), 0)
        if la.root_child and lb.root_child:
            candidate = self.root
        if candidate is not None:
            move = Move(b, a, candidate == self.root, self.arity, 0)
            return move, candidate, None

        rb = self.lookup((b,), 1)
        candidate = self.lookup((a, b), 1)
        if rb is None:
            return None
        if la.root_child and rb.root_child:
            candidate = self.root
        if candidate is None:
            return None
        move = Move(b, a, candidate == self.root, self.arity, rb.weighted_paths + 1)
        return move, candidate, rb

    def reduce(self, located):
        move, pa, rb = located
        a, b = move.second, move.first
        al, bl = self.lookup((a,), 0), self.lookup((b,), 0)
        if move.degree == 0 and move.root_tail and self.arity == 2:
            return Representation(Counter({Row((1,), 0, 0, False): 1}), (a,))
        suppress_pa = not move.root_tail
        index_a, index_b = self.index[a], self.index[b]
        updated = Counter()
        for row, amount in self.rows.items():
            r, w, direct, mu = row.retic_paths, row.weighted_paths, row.root_child, row.leaves
            if row == pa and suppress_pa:
                continue
            if move.degree == 0:
                if row == bl:
                    continue
                if row == al and suppress_pa:
                    direct = pa.root_child
                mu = mu[:index_b] + mu[index_b + 1:]
            else:
                if row == rb and move.degree == 2:
                    continue
                A = mu[index_a] if row != al else 0
                B = mu[index_b] if row != bl else 0
                mu = mu[:index_b] + (mu[index_b] - A,) + mu[index_b + 1:]
                if move.degree > 2:
                    r -= A
                    w -= (move.degree - 2) * A + B
                else:
                    r -= B
                    w -= B
                if row == al and suppress_pa:
                    direct = pa.root_child
                if row == bl and move.degree == 2:
                    direct = rb.root_child and not move.root_tail
                if row == rb and move.root_tail:
                    direct = False
            updated[Row(mu, r, w, direct)] += amount
        return Representation(updated, self.labels if move.degree else tuple(x for x in self.labels if x != b))


def reinstate(graph, move):
    """Invert one recognized reduction, with fresh internal names."""
    g = {v: list(children) for v, children in graph.items()}
    incoming = parents(g)
    root, = (v for v in g if not incoming[v])
    a, b = move.second, move.first

    def fresh():
        i = len(g)
        while ("internal", i) in g:
            i += 1
        return ("internal", i)

    def subdivide(v):
        u, = incoming[v]
        new = fresh()
        g[u][g[u].index(v)] = new
        g[new] = [v]
        return new

    if move.degree == 0:
        if len(g) == 1:
            g[fresh()] = [a, b]
        else:
            p = root if move.root_tail else subdivide(a)
            g[p].append(b)
        g[b] = []
    else:
        pa = root if move.root_tail else subdivide(a)
        rb = subdivide(b) if move.degree == 2 else incoming[b][0]
        g[pa].append(rb)
    return {v: tuple(out) for v, out in g.items()}


def decode(rows, labels):
    """Decode a multiset known to come from an orchard network."""
    state = Representation(rows, labels)
    moves = []
    while len(state.rows) > 1 or sum(state.rows.values()) > 1:
        found = next((step for b, a in permutations(state.labels, 2)
                      if (step := state.locate(b, a)) is not None), None)
        if found is None:
            raise ValueError("no valid reduction under the orchard promise")
        moves.append(found[0])
        state = state.reduce(found)
    leaf, = state.labels
    graph = {leaf: ()}
    for move in reversed(moves):
        graph = reinstate(graph, move)
    return graph
