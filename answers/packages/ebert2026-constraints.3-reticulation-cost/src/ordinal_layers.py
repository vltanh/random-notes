"""Exact reticulation, level and extra-leaf costs of ordinal LCA layers."""
import argparse
from collections import deque
from dataclasses import dataclass
from itertools import permutations, product
import json
from pathlib import Path


@dataclass(frozen=True)
class Costs:
    binary_reticulations: int
    binary_level: int
    normal_extra_leaves: int
    unrestricted_excess: int
    unrestricted_reticulate_vertices: int


def costs(widths):
    widths = tuple(widths)
    if not widths or any(type(w) is not int or w < 1 for w in widths):
        raise ValueError('widths must be a nonempty list of positive integers')
    r = sum(w - 1 for w in widths)
    return Costs(r, max(widths) - 1, sum(max(0, w - 2) for w in widths),
                 r, sum(w > 1 for w in widths))


def marker_layers(widths):
    i = 1  # Label 0 is the focal leaf.
    blocks = []
    for width in widths:
        blocks.append(tuple(range(i, i + width)))
        i += width
    return tuple(blocks)


def native_constraints(widths):
    """Ebert--Hellmuth R,F rows, with identical meaning for all three F modes."""
    widths = tuple(widths)
    costs(widths)
    layers = marker_layers(widths)
    required = [((0, a), (0, a)) for layer in layers for a in layer]
    forbidden = [((a, a), (0, b)) for layer in layers for a, b in permutations(layer, 2)]
    for above, below in zip(layers, layers[1:]):
        required.extend(((0, b), (0, a)) for b, a in product(below, above))
    return required, forbidden


def construct(widths, mode='binary-normal', extra_leaves=None):
    """Construct an optimum witness on the fixed leaf labels plus supplied extras."""
    widths = tuple(widths)
    bound = costs(widths)
    minimum_extra = bound.normal_extra_leaves if mode == 'binary-normal' else 0
    if mode not in ('binary', 'binary-normal', 'nonbinary-normal'):
        raise ValueError('invalid construction mode')
    if extra_leaves is None:
        extra_leaves = minimum_extra
    if type(extra_leaves) is not int or extra_leaves < minimum_extra:
        raise ValueError(f'{mode} needs at least {minimum_extra} extra leaves')
    next_guard = 1 + sum(widths)
    leaf_count = next_guard + extra_leaves
    graph = {i: [] for i in range(leaf_count)}
    next_internal = -1

    def node(children):
        nonlocal next_internal
        u = next_internal
        next_internal -= 1
        graph[u] = children
        return u

    continuation = 0
    for layer in reversed(marker_layers(widths)):
        width = len(layer)
        if width == 1:
            continuation = node([layer[0], continuation])
            continue
        if mode == 'nonbinary-normal':
            merge = node([continuation])
            continuation = node([node([a, merge]) for a in layer])
            continue
        merges = [node([continuation])]
        for _ in range(width - 2):
            downstream = merges[-1]
            if mode == 'binary-normal':
                downstream = node([next_guard, downstream])
                next_guard += 1
            merges.append(node([downstream]))
        merges.reverse()
        outputs = [merges[0], *merges]
        terminals = [node([a, out]) for a, out in zip(layer, outputs)]
        continuation = terminals.pop()
        for terminal in reversed(terminals):
            continuation = node([terminal, continuation])
    for unused in range(next_guard, leaf_count):
        continuation = node([unused, continuation])
    return graph


class Dag:
    def __init__(self, graph):
        self.graph = graph
        self.parents = {v: [] for v in graph}
        for u, children in graph.items():
            if len(set(children)) != len(children):
                raise ValueError('parallel arcs')
            for v in children:
                self.parents[v].append(u)
        count = {v: len(parents) for v, parents in self.parents.items()}
        roots = [u for u in graph if count[u] == 0]
        if len(roots) != 1:
            raise ValueError('expected a unique root')
        self.root = roots[0]
        ready = deque(roots)
        self.order = []
        while ready:
            u = ready.popleft()
            self.order.append(u)
            for v in graph[u]:
                count[v] -= 1
                if not count[v]:
                    ready.append(v)
        if len(self.order) != len(graph):
            raise ValueError('directed cycle')
        self.rank = {u: i for i, u in enumerate(self.order)}
        self.down = {}
        for u in reversed(self.order):
            self.down[u] = {u}.union(*(self.down[v] for v in graph[u]))

    def lca(self, p):
        a, b = p
        least = []
        for v in self.order:
            if (a in self.down[v] and b in self.down[v]
                    and not any(a in self.down[w] and b in self.down[w] for w in self.graph[v])):
                least.append(v)
        if len(least) != 1:
            raise ValueError(f'pair {p} has no unique LCA')
        return least[0]

    def binary(self):
        if len(self.graph[self.root]) != 2:
            return False
        return all((len(ps), len(self.graph[v])) in ((1, 0), (1, 2), (2, 1))
                   for v, ps in self.parents.items() if v != self.root)

    def tree_child(self):
        return all(not children or any(len(self.parents[v]) == 1 for v in children)
                   for children in self.graph.values())

    def shortcut_free(self):
        return all(not any(v in self.down[w] for w in children if w != v)
                   for children in self.graph.values() for v in children)

    def layered_lcas(self, widths):
        """Independently verify the native input in any of the three modes."""
        required, forbidden = native_constraints(widths)
        pairs = {pair for row in required + forbidden for pair in row}
        lca = {p: self.lca(p) for p in pairs}
        for p, q in required:
            if lca[p] not in self.down[lca[q]] or (p != q and lca[p] == lca[q]):
                raise ValueError('required comparison failed')
        for p, q in forbidden:
            # The singleton and distinct-pair LCA cannot be equal.
            if lca[p] in self.down[lca[q]]:
                raise ValueError('forbidden comparison failed')
        return tuple(tuple(lca[(0, a)] for a in layer) for layer in marker_layers(widths))

    def excess(self):
        return sum(max(len(ps) - 1, 0) for ps in self.parents.values())

    def reticulation_vertices(self):
        return sum(len(ps) > 1 for ps in self.parents.values())

    def level(self):
        """Maximum number of reticulate vertices in an undirected block."""
        undirected = {v: self.parents[v] + children for v, children in self.graph.items()}
        low = {self.root: 0}
        index = {self.root: 0}
        frame = [(self.root, None, iter(undirected[self.root]))]
        edges = []
        best = 0
        while frame:
            u, parent, neighbors = frame[-1]
            v = next(neighbors, None)
            if v is None:
                frame.pop()
                if parent is None:
                    continue
                low[parent] = min(low[parent], low[u])
                if low[u] >= index[parent]:
                    block = set()
                    while edges:
                        e = edges.pop()
                        block.update(e)
                        if e == (parent, u):
                            break
                    best = max(best, sum(len(self.parents[w]) > 1 for w in block))
            elif v not in index:
                index[v] = low[v] = len(index)
                edges.append((u, v))
                frame.append((v, u, iter(undirected[v])))
            elif v != parent and index[v] < index[u]:
                low[u] = min(low[u], index[v])
                edges.append((u, v))
        return best


def merge_certificates(dag, widths):
    """Extract the path-union lower-bound witnesses from any native realization."""
    layers = dag.layered_lcas(widths)
    reports = []
    guards = set()
    merging_vertices = set()
    binary_tree_child = dag.binary() and dag.tree_child()
    marker_labels = {a for layer in marker_layers(widths) for a in layer}
    for i, layer in enumerate(layers):
        if len(layer) == 1:
            continue
        next_marker = layers[i + 1][0] if i + 1 < len(layers) else 0
        common = set.intersection(*(dag.down[v] for v in layer))
        topmost = min((v for v in common if next_marker in dag.down[v]), key=dag.rank.get)
        used = set()
        for start in layer:
            u = start
            while u != topmost:
                v = next(v for v in dag.graph[u] if topmost in dag.down[v])
                used.add((u, v))
                u = v
        degree = {}
        for _, v in used:
            degree[v] = degree.get(v, 0) + 1
        merge = {v for v, d in degree.items() if d > 1}
        assert topmost in merge
        assert not (merge & merging_vertices)
        merging_vertices.update(merge)
        excess = sum(degree[v] - 1 for v in merge)
        assert excess == len(layer) - 1
        witnesses = {}
        if binary_tree_child:
            for v in merge - {topmost}:
                t = v
                while dag.graph[t]:
                    t = next(c for c in dag.graph[t] if len(dag.parents[c]) == 1)
                assert t != 0 and t not in marker_labels and t not in guards
                witnesses[v] = t
                guards.add(t)
        reports.append({'layer': i, 'topmost': topmost, 'excess': excess,
                        'path_arcs': sorted(used), 'guard_witnesses': witnesses})
    return reports


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('widths', nargs='+', type=int)
    parser.add_argument('--mode', choices=('binary', 'binary-normal', 'nonbinary-normal'),
                        default='binary-normal')
    parser.add_argument('--extra-leaves', type=int)
    args = parser.parse_args()
    graph = construct(args.widths, args.mode, args.extra_leaves)
    dag = Dag(graph)
    required, forbidden = native_constraints(args.widths)
    print(json.dumps({'costs': costs(args.widths).__dict__, 'children': graph,
                      'required': required, 'forbidden': forbidden,
                      'reticulations': dag.reticulation_vertices(),
                      'level': dag.level(), 'certificates': merge_certificates(dag, args.widths)}))
