"""Independent native PPS integer-program construction."""

from dataclasses import dataclass


@dataclass
class Program:
    cost: dict
    inequalities: list
    equalities: list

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
        if result.status == 2:
            return float("inf")
        assert result.success, result.message
        return result.fun


def incoming(graph):
    parents = [[] for _ in graph.labels]
    for u, v in graph.edges:
        parents[v].append(u)
    return parents


def pps(graph, alphabet=(0, 1)):
    parents = incoming(graph)
    cost, rows = {}, []
    for v, label in enumerate(graph.labels):
        if v == graph.root:
            rows.append(({("a", v, s): 1 for s in alphabet}, 1))
        elif label is None:
            balance = {("a", v, s): 1 for s in alphabet}
            for s in alphabet:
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
            rows.append(({("a", u, s): -1 for s in alphabet}, -1))
    return Program(cost, rows, [])
