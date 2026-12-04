"""Local lineage marginals and reusable width-two junction-tree messages."""

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations, product
from math import inf


@dataclass(frozen=True)
class Factor:
    scope: tuple

    def local(self, assignment):
        own = assignment[-1]
        if len(assignment) == 1:
            return 0
        if own.bit_count() > sum(a.bit_count() for a in assignment[:-1]):
            return inf
        inherited = 0
        for parent in assignment[:-1]:
            inherited |= parent
        return (own & ~inherited).bit_count()


class Problem:
    """The input's labels are integers, with None at unnamed internal vertices."""

    def __init__(self, graph, alphabet):
        from collections import deque

        self.graph = graph
        self.bits = {label: 1 << i for i, label in enumerate(sorted(set(alphabet)))}
        if not self.bits or any(label is not None and label not in self.bits
                                for label in graph.labels):
            raise ValueError("the alphabet must include every observed state")
        size = len(graph.labels)
        parent = [[] for _ in graph.labels]
        children = [[] for _ in graph.labels]
        for u, v in graph.edges:
            parent[v].append(u)
            children[u].append(v)
        if any(len(incoming) > 2 for incoming in parent):
            raise ValueError("the factor implementation assumes binary input")
        if any(bool(parent[v]) != (v != graph.root) for v in range(size)):
            raise ValueError("expected one root")
        indegree = list(map(len, parent))
        ready = deque([graph.root])
        paths = [0] * size
        paths[graph.root] = 1
        visited = 0
        while ready:
            u = ready.popleft()
            visited += 1
            for v in children[u]:
                paths[v] = min(len(self.bits), paths[v] + paths[u])
                indegree[v] -= 1
                if indegree[v] == 0:
                    ready.append(v)
        if visited != size:
            raise ValueError("expected an acyclic input")

        domain = []
        for v, label in enumerate(graph.labels):
            if label is None:
                domain.append(tuple(sum(bits) for length in range(1, paths[v]+1)
                                    for bits in combinations(self.bits.values(), length)))
            else:
                domain.append((self.bits[label],))
        self.domain = tuple(domain)
        self.factor = tuple(Factor(tuple(incoming) + (v,)) for v, incoming in enumerate(parent))

    def moral_graph(self):
        graph = [set() for _ in self.domain]
        for term in self.factor:
            for a, b in combinations(term.scope, 2):
                graph[a].add(b)
                graph[b].add(a)
        return graph


def factor_bound(problem, pins=()):
    """Full intersection-consistency bound on the original scopes of size ≤ 3."""
    domains = [set(domain) for domain in problem.domain]
    for vertex, state, included in pins:
        bit = problem.bits[state]
        domains[vertex] = {mask for mask in domains[vertex] if bool(mask & bit) == included}

    regions = []
    for factor in problem.factor:
        rows = [(config, factor.local(config))
                for config in product(*(sorted(domains[v]) for v in factor.scope))]
        regions.append((factor.scope, rows))
    return _region_bound(regions)


def _region_bound(regions):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_array

    costs = []
    normalizations = []
    projection = defaultdict(list)
    for scope, allowed in regions:
        columns = []
        subs = [tuple(sorted(s)) for length in range(1, len(scope)+1)
                for s in combinations(scope, length)]
        views = {s: defaultdict(list) for s in subs}
        index = {v: i for i, v in enumerate(scope)}
        for config, charge in allowed:
            if charge == inf:
                continue
            col = len(costs)
            costs.append(charge)
            columns.append(col)
            for subset in subs:
                key = tuple(config[index[v]] for v in subset)
                views[subset][key].append(col)
        if not columns:
            return inf
        normalizations.append(columns)
        for subset, view in views.items():
            projection[subset].append(view)

    rows, cols, coefficients, rhs = [], [], [], []

    def equation(added, removed, total):
        row = len(rhs)
        rhs.append(total)
        for column in added:
            rows.append(row)
            cols.append(column)
            coefficients.append(1)
        for column in removed:
            rows.append(row)
            cols.append(column)
            coefficients.append(-1)

    for columns in normalizations:
        equation(columns, (), 1)
    for first, *later in projection.values():
        for second in later:
            for key in first.keys() | second.keys():
                equation(first.get(key, ()), second.get(key, ()), 0)
    matrix = coo_array((np.asarray(coefficients, dtype=float), (rows, cols)),
                       shape=(len(rhs), len(costs))).tocsr()
    result = linprog(costs, A_eq=matrix, b_eq=rhs, bounds=(0, None), method="highs")
    if result.status == 2:
        return inf
    if not result.success:
        raise RuntimeError(result.message)
    return result.fun


@dataclass(frozen=True)
class Elimination:
    order: tuple
    bag: tuple
    parent: tuple


def width_two(problem):
    """A width-two decomposition by minor-preserving degree-two elimination."""
    edges = problem.moral_graph()
    size = len(edges)
    pending = [v for v, neighbors in enumerate(edges) if len(neighbors) <= 2]
    order = []
    alive = set(range(size))
    bag = [None] * size
    while pending:
        v = pending.pop()
        if v not in alive:
            continue
        later = sorted(edges[v])
        if len(later) > 2:
            continue
        alive.remove(v)
        order.append(v)
        bag[v] = (v, *later)
        if len(later) == 2:
            a, b = later
            edges[a].add(b)
            edges[b].add(a)
        for u in later:
            edges[u].remove(v)
            if len(edges[u]) <= 2:
                pending.append(u)
    if alive:
        raise ValueError("moral treewidth exceeds two")
    rank = {v: i for i, v in enumerate(order)}
    parent = [min(B[1:], key=rank.__getitem__, default=None) for B in bag]
    return Elimination(tuple(order), tuple(bag), tuple(parent))


class CachedJunction:
    """Exact bound, solution and path-local updates for the moral-width-two case."""

    def __init__(self, problem):
        self.problem = problem
        self.decomposition = width_two(problem)
        order, bags, parent = (self.decomposition.order, self.decomposition.bag,
                               self.decomposition.parent)
        self.root = order[-1]
        rank = {v: i for i, v in enumerate(order)}
        size = len(order)
        assigned = [[] for _ in order]
        for factor in problem.factor:
            home = min(factor.scope, key=rank.__getitem__)
            assigned[home].append(factor)

        self.rows, self.local = [], []
        self.condition = [{} for _ in order]
        self.message, self.witness = [{} for _ in order], [{} for _ in order]
        self.finite, self.missing = [], []
        self.parent_view = [None] * size
        for v, bag in enumerate(bags):
            index = {u: i for i, u in enumerate(bag)}
            self.rows.append(tuple(product(*(problem.domain[u] for u in bag))))
            self.local.append([
                sum(term.local(tuple(config[index[u]] for u in term.scope))
                    for term in assigned[v])
                for config in self.rows[v]
            ])
            self.finite.append([0] * len(self.rows[v]))
            self.missing.append([0] * len(self.rows[v]))
        for v, p in enumerate(parent):
            if p is not None:
                index = [bags[p].index(u) for u in bags[v][1:]]
                self.parent_view[v] = [tuple(row[i] for i in index) for row in self.rows[p]]
        for v in order:
            self._refresh(v)
            if parent[v] is not None:
                self._propagate(v, old=None)
        self.last_touched = len(order)

    def _refresh(self, v):
        message, witness = {}, {}
        required = sum(bit for bit, include in self.condition[v].items() if include)
        forbidden = sum(bit for bit, include in self.condition[v].items() if not include)
        for i, row in enumerate(self.rows[v]):
            if self.local[v][i] == inf or self.missing[v][i]:
                continue
            if row[0] & required != required or row[0] & forbidden:
                continue
            key = row[1:]
            cost = self.local[v][i] + self.finite[v][i]
            if cost < message.get(key, inf):
                message[key] = cost
                witness[key] = row
        self.message[v] = message
        self.witness[v] = witness

    def _propagate(self, child, old):
        parent = self.decomposition.parent[child]
        new = self.message[child]
        for i, key in enumerate(self.parent_view[child]):
            if old is not None:
                if key in old:
                    self.finite[parent][i] -= old[key]
                else:
                    self.missing[parent][i] -= 1
            if key in new:
                self.finite[parent][i] += new[key]
            else:
                self.missing[parent][i] += 1

    def pin(self, vertex, state, included):
        """Set an indicator to True or False, or release its existing pin with None."""
        bit = self.problem.bits[state]
        if included is None:
            self.condition[vertex].pop(bit, None)
        else:
            self.condition[vertex][bit] = included
        self.last_touched = 0
        v = vertex
        while v is not None:
            old = self.message[v]
            self._refresh(v)
            parent = self.decomposition.parent[v]
            if parent is not None:
                self._propagate(v, old)
            self.last_touched += 1
            v = parent
        return self.value

    @property
    def value(self):
        return self.message[self.root].get((), inf)

    def lp_value(self):
        """Independently solve the continuous bag-marginal LP for the current pins."""
        regions = []
        for v, scope in enumerate(self.decomposition.bag):
            wanted = self.condition[v]
            allowed = [(row, cost) for row, cost in zip(self.rows[v], self.local[v], strict=True)
                       if all(bool(row[0] & bit) == include for bit, include in wanted.items())]
            regions.append((scope, allowed))
        return _region_bound(regions)

    def labeling(self):
        if self.value == inf:
            return None
        result = {}
        for v in reversed(self.decomposition.order):
            bag = self.decomposition.bag[v]
            key = tuple(result[u] for u in bag[1:])
            result[v] = self.witness[v][key][0]
        return result
