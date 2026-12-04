"""Exact completion of partial triples by a near-reticulation-free normal network."""

from collections import deque
from dataclasses import dataclass
import argparse
from itertools import combinations
import json
from pathlib import Path

from z3 import And, Bool, BoolVal, Implies, Not, Or, PbEq, PbLe, Solver, is_true, sat, unsat


@dataclass(frozen=True)
class SearchResult:
    status: str
    graph: tuple[tuple[int, ...], ...] | None
    reticulations: int | None
    cuts: int
    detail: str = ''


def checked_rows(n, rows):
    result = set()
    for a, b, c in rows:
        if len({a, b, c}) != 3 or any(type(x) is not int or not 0 <= x < n
                                     for x in (a, b, c)):
            raise ValueError('every triple uses three distinct taxa from range(n)')
        result.add((min(a, b), max(a, b), c))
    return result


def tree_witness(n, rows):
    """Aho BUILD for the zero-reticulation option, refining multifurcations."""
    def build(taxa, triples):
        if len(taxa) == 1:
            return next(iter(taxa))
        neighbors = {a: set() for a in taxa}
        for a, b, _ in triples:
            neighbors[a].add(b)
            neighbors[b].add(a)
        remaining = set(taxa)
        children = []
        while remaining:
            start = min(remaining)
            todo = [start]
            part = {start}
            while todo:
                for child in neighbors[todo.pop()] - part:
                    todo.append(child)
                    part.add(child)
            if part == taxa:
                return None
            remaining -= part
            nested = [row for row in triples if set(row) <= part]
            child = build(part, nested)
            if child is None:
                return None
            children.append(child)
        result = children.pop()
        for child in reversed(children):
            result = (child, result)
        return result

    tree = build(set(range(n)), rows)
    if tree is None:
        return None
    graph = [None] * (n - 1) + [()] * n
    next_internal = 0

    def store(node):
        nonlocal next_internal
        if isinstance(node, int):
            return n - 1 + node
        address = next_internal
        next_internal += 1
        graph[address] = tuple(store(child) for child in node)
        return address

    store(tree)
    return tuple(graph)


def embedding(graph, row):
    """Return one embedded triple's arcs by a two/three-head topological sweep."""
    a, b, c = row
    targets = (c, a, b)
    parents = {}
    queue = deque()

    def enqueue(heads, previous, added_edges):
        if heads not in parents and len(set(heads)) == len(heads):
            parents[heads] = (previous, added_edges)
            queue.append(heads)

    for v, children in enumerate(graph):
        if len(children) == 2:
            x, y = children
            enqueue((x, y), None, ((v, x), (v, y)))
            enqueue((y, x), None, ((v, y), (v, x)))
    while queue:
        heads = queue.popleft()
        before = len(heads) == 2
        if before and not graph[heads[1]]:
            continue
        if any(not graph[v] and v != targets[i] for i, v in enumerate(heads)):
            continue
        active = [v for v in heads if graph[v]]
        if not active:
            arcs = []
            current = heads
            while current is not None:
                current, added = parents[current]
                arcs.extend(added)
            return tuple(arcs)
        v = min(active)
        i = heads.index(v)
        for w in graph[v]:
            enqueue(heads[:i] + (w,) + heads[i + 1:], heads, ((v, w),))
        if before and i == 1 and len(graph[v]) == 2:
            x, y = graph[v]
            enqueue((heads[0], x, y), heads, ((v, x), (v, y)))
            enqueue((heads[0], y, x), heads, ((v, y), (v, x)))
    return None


def graph_parents(graph):
    parents = [[] for _ in graph]
    for u, children in enumerate(graph):
        for v in children:
            parents[v].append(u)
    return parents


def path_between(graph, start, stop):
    queue = deque([start])
    previous = {start: None}
    while queue and stop not in previous:
        u = queue.popleft()
        for v in graph[u]:
            if v <= stop and v not in previous:
                previous[v] = u
                queue.append(v)
    if stop not in previous:
        return None
    edges = []
    while stop != start:
        u = previous[stop]
        edges.append((u, stop))
        stop = u
    return tuple(edges)


def shortcuts(graph):
    for v, parents in enumerate(graph_parents(graph)):
        if len(parents) == 2:
            a, b = parents
            if (path := path_between(graph, a, b)) is not None:
                yield path + ((a, v), (b, v))


def card_eq(bits, count):
    return PbEq([(b, 1) for b in bits], count) if bits else BoolVal(count == 0)


def card_le_one(bits):
    return PbLe([(b, 1) for b in bits], 1) if len(bits) > 1 else BoolVal(True)


class Encoding:
    def __init__(self, n, r, present):
        self.n = n
        self.internal = n + 2 * r - 1
        self.size = self.internal + n
        self.solver = Solver()
        self.solver.set(random_seed=1)
        self.edge = {
            (u, v): Bool(f'e_{u}_{v}')
            for u in range(self.internal) for v in range(u + 1, self.size)
        }
        self.in_arcs = [[] for _ in range(self.size)]
        self.out_arcs = [[] for _ in range(self.size)]
        for u, v in self.edge:
            self.in_arcs[v].append((u, v))
            self.out_arcs[u].append((u, v))
        retic = [BoolVal(False)] + [Bool(f'r_{v}') for v in range(1, self.internal)]
        retic += [BoolVal(False)] * n
        self.solver.add(card_eq(retic[1:self.internal], r))
        retic_parent = [Bool(f'p_{v}') for v in range(self.internal)] + [BoolVal(False)] * n
        self.solver.add(Not(retic_parent[0]))
        for v in range(self.size):
            incoming = [self.edge[e] for e in self.in_arcs[v]]
            outgoing = [self.edge[e] for e in self.out_arcs[v]]
            if v == 0:
                self.solver.add(card_eq(outgoing, 2))
            elif v < self.internal:
                self.solver.add(Implies(retic[v], And(card_eq(incoming, 2), card_eq(outgoing, 1))))
                self.solver.add(Implies(Not(retic[v]), And(card_eq(incoming, 1), card_eq(outgoing, 2))))
            else:
                self.solver.add(card_eq(incoming, 1))
            if v < self.internal:
                retic_children = [And(self.edge[e], retic[e[1]]) for e in self.out_arcs[v]
                                  if e[1] < self.internal]
                self.solver.add(retic_parent[v] == Or(*retic_children))
                self.solver.add(card_le_one(retic_children))
                self.solver.add(Implies(retic[v], Not(retic_parent[v])))
        for (u, v), edge in self.edge.items():
            # Adjacent reticulation parents or a reticulation whose child
            # is a reticulation parent would be a forbidden near pattern.
            if v < self.internal:
                self.solver.add(Implies(And(edge, retic_parent[v]),
                                        Not(Or(retic[u], retic_parent[u]))))
        for i, (a, b, c) in enumerate(sorted(present)):
            self.add_triple(i, (a, b, c))

    def add_triple(self, i, row):
        taxon_vertices = [self.internal + leaf for leaf in row]
        flow = [{arc: Bool(f'f_{i}_{j}_{arc[0]}_{arc[1]}') for arc in self.edge}
                for j in range(3)]
        used = {}
        for arc, exists in self.edge.items():
            used[arc] = Or(*(path[arc] for path in flow))
            self.solver.add(Implies(used[arc], exists))
        separating_vertices = []
        for v in range(self.size):
            self.solver.add(card_le_one([used[arc] for arc in self.in_arcs[v]]))
            visits = []
            for leaf, path in zip(taxon_vertices, flow):
                incoming = [path[arc] for arc in self.in_arcs[v]]
                outgoing = [path[arc] for arc in self.out_arcs[v]]
                visits.append(Or(*incoming))
                if v == 0:
                    self.solver.add(card_eq(outgoing, 1))
                elif v == leaf:
                    self.solver.add(card_eq(incoming, 1))
                elif v >= self.internal:
                    self.solver.add(Not(Or(*incoming)))
                else:
                    self.solver.add(card_le_one(outgoing))
                    self.solver.add(Or(*incoming) == Or(*outgoing))
            if 0 < v < self.internal:
                separating_vertices.append(And(visits[0], visits[1], Not(visits[2])))
        self.solver.add(Or(*separating_vertices))

    def block_embedding(self, arcs):
        self.solver.add(Not(And(*(self.edge[arc] for arc in arcs))))

    def decode(self):
        model = self.solver.model()
        return tuple(tuple(arc[1] for arc in arcs if is_true(model.eval(self.edge[arc])))
                     for arcs in self.out_arcs)


def complete(n, present, absent=(), *, cap=None, timeout_ms=None):
    """Return a witness, an infeasible status, or unknown after a solver limit.

    Taxa are 0,...,n-1 and refer to the last n entries of a returned graph.
    With cap omitted the search covers the entire requested network class.
    """
    if type(n) is not int or n < 1:
        raise ValueError('n must be a positive integer')
    if cap is not None and (type(cap) is not int or cap < 0):
        raise ValueError('the optional reticulation cap must be a nonnegative integer')
    if timeout_ms is not None and (type(timeout_ms) is not int or timeout_ms < 1):
        raise ValueError('the optional solver timeout must be a positive integer')
    present = checked_rows(n, present)
    absent = checked_rows(n, absent)
    if present & absent:
        return SearchResult('infeasible', None, None, 0, 'opposite assertions for one triple')
    last = (n - 1) // 2
    if cap is not None:
        last = min(cap, last)
    tree = tree_witness(n, present)
    cuts = 0
    if tree is not None:
        if not any(embedding(tree, tuple(n - 1 + x for x in row)) for row in absent):
            return SearchResult('feasible', tree, 0, 0)
        first = 0  # BUILD's particular refinement may violate a negative row.
    else:
        first = 1
    multiplicity = {}
    for row in present:
        taxa = frozenset(row)
        multiplicity[taxa] = multiplicity.get(taxa, 0) + 1
    if 3 in multiplicity.values():
        first = max(first, 2)
    for r in range(first, last + 1):
        encoding = Encoding(n, r, present)
        if timeout_ms is not None:
            encoding.solver.set(timeout=timeout_ms)
        while True:
            outcome = encoding.solver.check()
            if outcome == unsat:
                break
            if outcome != sat:
                return SearchResult('unknown', None, None, cuts, encoding.solver.reason_unknown())
            graph = encoding.decode()
            before = cuts
            for certificate in shortcuts(graph):
                encoding.block_embedding(certificate)
                cuts += 1
            if cuts != before:
                continue
            for row in sorted(absent):
                certificate = embedding(graph, tuple(encoding.internal + x for x in row))
                if certificate:
                    encoding.block_embedding(certificate)
                    cuts += 1
            if cuts == before:
                for row in present:
                    assert embedding(graph, tuple(encoding.internal + x for x in row))
                return SearchResult('feasible', graph, r, cuts)
    return SearchResult('infeasible', None, None, cuts)


def ambiguity(n, present, absent=(), *, cap=None, timeout_ms=None):
    """Find a second distinct completion or certify uniqueness under the given cap."""
    present, absent = checked_rows(n, present), checked_rows(n, absent)
    first = complete(n, present, absent, cap=cap, timeout_ms=timeout_ms)
    if first.status != 'feasible':
        return first.status, first, None
    unknown = False
    for a, b, c in combinations(range(n), 3):
        for row in ((a, b, c), (a, c, b), (b, c, a)):
            if row in present or row in absent:
                continue
            translated = tuple(len(first.graph) - n + x for x in row)
            if embedding(first.graph, translated):
                other = complete(n, present, absent | {row}, cap=cap, timeout_ms=timeout_ms)
            else:
                other = complete(n, present | {row}, absent, cap=cap, timeout_ms=timeout_ms)
            if other.status == 'feasible':
                return 'ambiguous', first, other
            unknown |= other.status == 'unknown'
    return ('unknown' if unknown else 'unique'), first, None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--cap', type=int)
    parser.add_argument('--timeout-ms', type=int)
    parser.add_argument('--ambiguity', action='store_true')
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    solver = ambiguity if args.ambiguity else complete
    result = solver(data['taxa'], data.get('present', ()), data.get('absent', ()),
                    cap=args.cap, timeout_ms=args.timeout_ms)
    if args.ambiguity:
        status, first, other = result
        print(json.dumps({'status': status, 'first': first.__dict__,
                          'other': None if other is None else other.__dict__}))
    else:
        print(json.dumps(result.__dict__))
