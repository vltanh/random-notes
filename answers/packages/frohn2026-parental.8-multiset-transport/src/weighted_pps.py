"""Bounded multiset transportation for weighted parental parsimony."""

from collections import defaultdict, deque
from dataclasses import dataclass


@dataclass(frozen=True)
class Network:
    vertices: tuple
    arcs: tuple
    root: int

    def __post_init__(self):
        if not self.vertices or len(set(self.vertices)) != len(self.vertices):
            raise ValueError("expected distinct vertices")
        incoming, outgoing = self.incidence()
        roots = [v for v in self.vertices if not incoming[v]]
        if roots != [self.root]:
            raise ValueError("expected one root")
        self.topological_order()

    def incidence(self):
        incoming = {v: [] for v in self.vertices}
        outgoing = {v: [] for v in self.vertices}
        for e, (u, v) in enumerate(self.arcs):
            if u not in outgoing or v not in incoming:
                raise ValueError("arc endpoint outside the network")
            outgoing[u].append(e)
            incoming[v].append(e)
        return incoming, outgoing

    def topological_order(self):
        incoming, outgoing = self.incidence()
        degree = {v: len(es) for v, es in incoming.items()}
        ready = deque([self.root])
        order = []
        while ready:
            u = ready.popleft()
            order.append(u)
            for e in outgoing[u]:
                v = self.arcs[e][1]
                degree[v] -= 1
                if degree[v] == 0:
                    ready.append(v)
        if len(order) != len(self.vertices):
            raise ValueError("expected a rooted DAG")
        return order


@dataclass(frozen=True)
class Problem:
    network: Network
    alphabet: tuple
    leaf_labels: dict
    required: dict
    cost: object

    def __post_init__(self):
        if not self.alphabet or len(set(self.alphabet)) != len(self.alphabet):
            raise ValueError("expected distinct states")
        _, outgoing = self.network.incidence()
        if set(self.leaf_labels) != {v for v, arcs in outgoing.items() if not arcs}:
            raise ValueError("every leaf needs exactly one observation")
        if any(s not in self.alphabet for s in self.leaf_labels.values()):
            raise ValueError("leaf label outside the alphabet")
        if any(v not in self.network.vertices or v in self.leaf_labels or
               s not in self.alphabet or n < 1 or not isinstance(n, int)
               for (v, s), n in self.required.items()):
            raise ValueError("requirements need valid internal vertices, states and counts")
        if any(self.cost(e, a, b) < 0
               for e in range(len(self.network.arcs)) for a in self.alphabet for b in self.alphabet):
            raise ValueError("transition costs must be nonnegative")

    @property
    def bound(self):
        return len(self.leaf_labels) + sum(self.required.values())


@dataclass(frozen=True)
class Solution:
    cost: object
    occurrences: dict


def solve(problem, *, distinct=False):
    """Return an optimal prefix-closed labeled path tree or None if infeasible."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import coo_array

    net = problem.network
    states = problem.alphabet
    incoming, _ = net.incidence()
    names, lower, upper, weights = {}, [], [], []

    def add(name, lo, hi, cost):
        names[name] = len(lower)
        lower.append(lo)
        upper.append(hi)
        weights.append(cost)

    for v in net.vertices:
        for a in states:
            lo = problem.required.get((v, a), 0)
            hi = 1 if distinct else problem.bound
            if v in problem.leaf_labels:
                lo = hi = int(a == problem.leaf_labels[v])
            if lo > hi:
                return None
            add(("m", v, a), lo, hi, 0)
    for e in range(len(net.arcs)):
        for a in states:
            for b in states:
                add(("z", e, a, b), 0, problem.bound, problem.cost(e, a, b))

    row_ids, columns, entries, right_lo, right_hi = [], [], [], [], []

    def row(terms, lo, hi):
        row_id = len(right_lo)
        right_lo.append(lo)
        right_hi.append(hi)
        for variable, coefficient in terms:
            row_ids.append(row_id)
            columns.append(names[variable])
            entries.append(coefficient)

    row(((("m", net.root, a), 1) for a in states), 1, 1)
    for e, (u, _) in enumerate(net.arcs):
        for a in states:
            terms = [(("m", u, a), -1)] + [(("z", e, a, b), 1) for b in states]
            row(terms, -np.inf, 0)
    for v in net.vertices:
        if v == net.root:
            continue
        for b in states:
            terms = [(("m", v, b), -1)] + [(("z", e, a, b), 1)
                                           for e in incoming[v] for a in states]
            row(terms, 0, 0)
    matrix = coo_array((np.asarray(entries, dtype=float), (row_ids, columns)),
                       shape=(len(right_lo), len(names))).tocsc()
    result = milp(np.asarray(weights, dtype=float), integrality=np.ones(len(names)),
                  bounds=Bounds(lower, upper), constraints=LinearConstraint(matrix, right_lo, right_hi))
    if result.status == 2:
        return None
    if not result.success:
        raise RuntimeError(result.message)
    assignment = {key: round(result.x[i]) for key, i in names.items()}
    if any(abs(assignment[key]-result.x[i]) > 1e-7 for key, i in names.items()):
        raise ArithmeticError("solver returned a nonintegral witness")
    return realize(problem, assignment)


def realize(problem, assignment):
    net = problem.network
    states = problem.alphabet
    incoming, _ = net.incidence()
    paths_at = defaultdict(list)
    root_state, = (a for a in states if assignment["m", net.root, a])
    paths_at[net.root, root_state].append(())
    label = {(): root_state}

    for v in net.topological_order():
        for e in incoming[v]:
            u, _ = net.arcs[e]
            for a in states:
                choices = iter(paths_at[u, a])
                for b in states:
                    for _ in range(assignment["z", e, a, b]):
                        path = next(choices) + (e,)
                        assert path not in label
                        label[path] = b
                        paths_at[v, b].append(path)
        for state in states:
            assert len(paths_at[v, state]) == assignment["m", v, state]

    retained = {()}
    targets = [(v, s, 1) for v, s in problem.leaf_labels.items()]
    targets.extend((v, s, count) for (v, s), count in problem.required.items())
    for v, state, count in targets:
        paths = paths_at[v, state]
        assert len(paths) >= count
        for path in paths[:count]:
            retained.update(path[:i] for i in range(1, len(path)+1))
    objective = sum(problem.cost(p[-1], label[p[:-1]], label[p]) for p in retained if p)
    return Solution(objective, {p: label[p] for p in retained})
