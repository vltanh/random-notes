"""Sharp partial-identification intervals from compatible alignment marginal data."""

from fractions import Fraction
from itertools import product
from typing import NamedTuple

from quality import column_pairs


class Arc(NamedTuple):
    tail: tuple[int, ...]
    head: tuple[int, ...]
    column: tuple[int | None, ...]


def grid(lengths):
    if len(lengths) < 2 or any(n < 0 for n in lengths) or not sum(lengths):
        raise ValueError("Expected at least two nonnegative row lengths with positive total")
    for tail in product(*(range(n + 1) for n in lengths)):
        choices = [(0, 1) if i < n else (0,) for i, n in zip(tail, lengths)]
        for steps in product(*choices):
            if any(steps):
                yield Arc(tail, tuple(i + d for i, d in zip(tail, steps)),
                          tuple(i if d else None for i, d in zip(tail, steps)))


def segment_interval(segment, throughput, arc_flow):
    """The bottleneck and excess-flow endpoints for a fixed positive-length arc segment."""
    if not segment:
        raise ValueError("Expected at least one arc")
    if any(a.head != b.tail for a, b in zip(segment, segment[1:])):
        raise ValueError("Arcs do not form a directed path")
    weights = [arc_flow[a] for a in segment]
    leakage = sum(throughput[arc.tail] - value for arc, value in zip(segment[1:], weights[1:]))
    return max(0, weights[0] - leakage), min(weights)


class Certificate(NamedTuple):
    value: Fraction
    flow: tuple[Fraction, ...]
    prices: tuple[Fraction, ...]


def solve_columns(lengths, pair_marginals, column_reward, edge_marginals=None):
    """Return exactly certified lower/upper values for additive column rewards.

    Columns and pair keys use zero-based residue coordinates. Missing keys supply
    no constraint. A feasible exact certificate is required for each endpoint.
    """
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    arcs = tuple(grid(lengths))
    origin = (0,) * len(lengths)
    target = tuple(lengths)
    nodes = tuple(product(*(range(n + 1) for n in lengths)))
    index = {node: n for n, node in enumerate(nodes)}
    pair_index = {key: len(nodes) + i for i, key in enumerate(pair_marginals)}
    known = {} if edge_marginals is None else edge_marginals
    edge_index = {a: len(nodes) + len(pair_marginals) + i for i, a in enumerate(known)}
    b = tuple(Fraction(int(node == origin) - int(node == target)) for node in nodes)
    b += tuple(map(Fraction, pair_marginals.values())) + tuple(map(Fraction, known.values()))
    if any(x < 0 or x > 1 for x in b[len(nodes):]):
        raise ValueError("Marginal probabilities must belong to [0, 1]")
    coefficients = []
    observed = set()
    edge_seen = set()
    for a in arcs:
        sparse = {index[a.tail]: 1, index[a.head]: -1}
        for key in column_pairs(a.column):
            if key in pair_index:
                sparse[pair_index[key]] = 1
                observed.add(key)
        if a in edge_index:
            sparse[edge_index[a]] = 1
            edge_seen.add(a)
        coefficients.append(sparse)
    if observed != pair_marginals.keys() or edge_seen != known.keys():
        raise ValueError("Marginal key is outside the alignment grid")

    data, rows, cols = [], [], []
    for j, sparse in enumerate(coefficients):
        for i, value in sparse.items():
            data.append(value)
            rows.append(i)
            cols.append(j)
    aeq = coo_matrix((data, (rows, cols)), shape=(len(b), len(arcs))).tocsr()
    c = tuple(Fraction(column_reward.get(a.column, 0)) for a in arcs)

    def certify(sign):
        objective = tuple(sign * val for val in c)
        x = linprog([float(v) for v in objective], A_eq=aeq, b_eq=[float(v) for v in b],
                    method="highs")
        if x.status == 2:
            raise ValueError("Linear solver found the supplied marginals infeasible")
        if not x.success:
            raise ArithmeticError(f"Linear solver failed: {x.message}")
        f = tuple(Fraction(float(v)).limit_denominator(10**8) for v in x.x)
        y = tuple(Fraction(float(v)).limit_denominator(10**8) for v in x.eqlin.marginals)
        lhs = [Fraction(0)] * len(b)
        for w, sparse in zip(f, coefficients):
            for i, value in sparse.items():
                lhs[i] += w * value
        primal = sum(w * v for w, v in zip(f, objective))
        dual = sum(w * v for w, v in zip(y, b))
        if (min(f) < 0 or tuple(lhs) != b or primal != dual
                or any(sum(value * y[i] for i, value in sparse.items()) > v
                       for sparse, v in zip(coefficients, objective))):
            raise ArithmeticError("Numerical solver output lacks an exact rational certificate")
        return Certificate(sign * primal, f, y)

    return certify(1), certify(-1)


def triple_interval(p_ab, p_ac, p_bc):
    """Exact with three one-residue rows, a universal bound in additional context."""
    values = tuple(map(Fraction, (p_ab, p_ac, p_bc)))
    if min(values) < 0 or max(values) > 1:
        raise ValueError("Pair probabilities must belong to [0, 1]")
    low = max(Fraction(0), (sum(values) - 1) / 2)
    high = min(values)
    if low > high:
        raise ValueError("Pair marginals violate transitivity")
    return low, high
