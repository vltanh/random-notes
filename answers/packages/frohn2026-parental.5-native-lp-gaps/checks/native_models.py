"""Literal PPS and SPS constraints with exact rational feasibility checks."""

from dataclasses import dataclass
from fractions import Fraction as F


@dataclass
class Program:
    cost: dict
    inequalities: list
    equalities: list

    def certificate(self, state, switches=None):
        values = dict(state) | (switches or {})
        for key in self.cost:
            needed = [sum(a * values[v] for v, a in row.items() if v != key) - rhs
                      for row, rhs in self.inequalities if row.get(key) == -1]
            values[key] = max([F(0)] + needed)
        for row, rhs in self.inequalities:
            assert sum(a * values[v] for v, a in row.items()) <= rhs
        for row, rhs in self.equalities:
            assert sum(a * values[v] for v, a in row.items()) == rhs
        assert all(0 <= value <= 1 for value in values.values())
        return sum(values[k] for k in self.cost)

    def solve(self, integer):
        import numpy as np
        from scipy.optimize import Bounds, LinearConstraint, milp
        from scipy.sparse import coo_array

        keys = dict.fromkeys(key for row, _ in self.inequalities + self.equalities for key in row)
        indexes = {key: i for i, key in enumerate(keys)}
        rows, columns, coeffs = [], [], []
        upper, lower = [], []
        for k, (row, rhs) in enumerate(self.inequalities + self.equalities):
            for key, coeff in row.items():
                rows.append(k)
                columns.append(indexes[key])
                coeffs.append(coeff)
            upper.append(rhs)
            lower.append(-np.inf if k < len(self.inequalities) else rhs)
        matrix = coo_array((np.asarray(coeffs, dtype=float), (rows, columns)),
                           shape=(len(upper), len(indexes))).tocsc()
        result = milp(np.array([self.cost.get(key, 0) for key in keys], dtype=float),
                      integrality=np.full(len(keys), int(integer)),
                      bounds=Bounds(np.zeros(len(keys)), np.ones(len(keys))),
                      constraints=LinearConstraint(matrix, lower, upper))
        assert result.success, result.message
        return result.fun


def incoming(graph):
    parents = [[] for _ in graph.labels]
    for u, v in graph.edges:
        parents[v].append(u)
    return parents


def pps(graph):
    parents = incoming(graph)
    cost, rows = {}, []
    for v, label in enumerate(graph.labels):
        if v == graph.root:
            rows.append(({("a", v, 0): 1, ("a", v, 1): 1}, 1))
        elif label is None:
            balance = {("a", v, s): 1 for s in (0, 1)}
            for s in (0, 1):
                charge = ("c", v, s)
                cost[charge] = 1
                row = {charge: -1, ("a", v, s): 1}
                for u in parents[v]:
                    row[("a", u, s)] = -1
                    balance[("a", u, s)] = -1
                rows.append((row, 0))
            rows.append((balance, 0))
        else:
            u, = parents[v]
            charge = ("c", v)
            cost[charge] = 1
            rows.append(({charge: -1, ("a", u, label): -1}, -1))
            rows.append(({("a", u, 0): -1, ("a", u, 1): -1}, -1))
    return Program(cost, rows, [])


def sps(graph):
    parents = incoming(graph)
    cost, rows, equalities = {}, [], []
    for u, v in graph.edges:
        charge = ("c", u, v)
        cost[charge] = 1
        for s in (0, 1):
            for sign in (-1, 1):
                row = {charge: -1, ("x", u, s): sign, ("x", v, s): -sign}
                if len(parents[v]) == 2:
                    row[("y", u, v)] = 1
                    rows.append((row, 1))
                else:
                    rows.append((row, 0))
    for v, label in enumerate(graph.labels):
        equalities.append(({("x", v, 0): 1, ("x", v, 1): 1}, 1))
        if label is not None:
            equalities.append(({("x", v, label): 1}, 1))
        if len(parents[v]) == 2:
            equalities.append(({("y", u, v): 1 for u in parents[v]}, 1))
    return Program(cost, rows, equalities)


def states(pairs, key):
    return {(key, v, s): F(pair[s]) for v, pair in pairs.items() for s in (0, 1)}


def assignment_spines(example):
    graph = example.graph
    pairs = {v: (F(1, 2), F(1, 2)) for v in range(len(graph.labels))}
    for v, label in enumerate(graph.labels):
        if label is not None:
            pairs[v] = (int(label == 0), int(label == 1))
    for h, leaf in example.hybrids:
        pairs[h] = pairs[leaf]
    hybrid_vertices = {h for h, _ in example.hybrids}
    switch = {("y", u, v): F(1, 2) for u, v in graph.edges if v in hybrid_vertices}
    return pairs, switch


def assignment_ladder(example):
    depth = len(example.levels)
    pairs = {}
    for j, (source, parents, hybrid) in enumerate(example.levels):
        rare = F(1, 2**(depth-j))
        common = 1-rare if j == 0 else F(1)
        for v in (source, *parents):
            pairs[v] = (common, rare)
        pairs[hybrid] = (F(1), 2*rare)
    return pairs
