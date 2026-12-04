"""Cherry picking and switching for small rooted binary networks."""

from dataclasses import dataclass
from functools import cache, cached_property
from itertools import permutations, product


@dataclass(frozen=True)
class Network:
    root: str
    arcs: frozenset

    @cached_property
    def children(self):
        result = {self.root: set()}
        for u, v in self.arcs:
            result.setdefault(u, set()).add(v)
            result.setdefault(v, set())
        return result

    @cached_property
    def parents(self):
        result = {v: [] for v in self.children}
        for u, v in sorted(self.arcs):
            result[v].append(u)
        return result

    @cached_property
    def leaves(self):
        return frozenset(v for v, children in self.children.items() if not children)

    @cached_property
    def reticulations(self):
        return tuple(sorted(v for v, parents in self.parents.items() if len(parents) == 2))

    def descendants(self, start):
        seen, stack = set(), list(self.children[start])
        while stack:
            v = stack.pop()
            if v not in seen:
                seen.add(v)
                stack.extend(self.children[v])
        return seen

    def check_tree_child(self):
        for v, children in self.children.items():
            parents = self.parents[v]
            expected = {(0, 2)} if v == self.root else {(1, 0), (1, 2), (2, 1)}
            assert (len(parents), len(children)) in expected
            assert not children or any(len(self.parents[w]) == 1 for w in children)
            assert v not in self.descendants(v)
        assert self.descendants(self.root) == set(self.children) - {self.root}

    def normal(self):
        return all(p not in self.descendants(q) and q not in self.descendants(p)
                   for p, q in (self.parents[r] for r in self.reticulations))

    def suppress(self):
        arcs, root = set(self.arcs), self.root
        while True:
            net = Network(root, frozenset(arcs))
            if len(net.children[root]) == 1:
                child, = net.children[root]
                arcs.remove((root, child))
                root = child
                continue
            unary = next((v for v in net.children
                          if len(net.parents[v]) == len(net.children[v]) == 1), None)
            if unary is None:
                return net
            parent, = net.parents[unary]
            child, = net.children[unary]
            arcs.remove((parent, unary))
            arcs.remove((unary, child))
            arcs.add((parent, child))

    def removable_arc(self, x, y):
        if x == y or not {x, y} <= self.leaves or len(self.leaves) < 2:
            return None
        px, = self.parents[x]
        py, = self.parents[y]
        if px == py:
            return (px, x)
        if len(self.parents[px]) == 2 and (py, px) in self.arcs:
            return (py, px)
        return None

    def pick(self, pair):
        arc = self.removable_arc(*pair)
        return Network(self.root, self.arcs - {arc}).suppress() if arc else self

    @cached_property
    def pairs(self):
        return tuple(pair for pair in permutations(sorted(self.leaves), 2)
                     if self.removable_arc(*pair))

    def tree_key(self, vertex=None):
        if vertex is None:
            assert not self.reticulations
            vertex = self.root
        if vertex in self.leaves:
            return vertex
        children = sorted(self.tree_key(child) for child in self.children[vertex])
        return "(" + ",".join(children) + ")"

    def restrictions(self, leaves):
        assert leaves and leaves <= self.leaves
        for choice in product(range(2), repeat=len(self.reticulations)):
            discarded = {(self.parents[r][i], r)
                         for r, i in zip(self.reticulations, choice, strict=True)}
            tree = Network(self.root, self.arcs - discarded).suppress()
            keep = set()
            for leaf in leaves:
                while leaf != tree.root:
                    parent, = tree.parents[leaf]
                    keep.add((parent, leaf))
                    leaf = parent
            yield Network(tree.root, frozenset(keep)).suppress()


def arcs(root, children):
    return Network(root, frozenset((u, v) for u, child_list in children.items()
                                   for v in child_list))


def spine(m):
    """One shortcut and one omitted leaf. The target has m leaves."""
    spine_nodes = ["root"] + [f"p{i}" for i in range(1, m)] + ["bottom"]
    children = {u: [v] for u, v in zip(spine_nodes, spine_nodes[1:])}
    children["root"].append("r")
    for i in range(1, m):
        children[f"p{i}"].append(f"a{i}")
    children["bottom"] = ["r", "y"]
    children["r"] = ["x"]
    target = {f"p{i}": [f"a{i}", f"p{i + 1}" if i < m - 1 else "x"]
              for i in range(1, m)}
    return arcs("root", children), arcs("p1", target)


def normal_witness():
    network = arcs("root", {
        "root": ["A", "q2"], "A": ["a", "q1"],
        "q1": ["r1", "p2"], "q2": ["r2", "p1"],
        "p1": ["r1", "y1"], "p2": ["r2", "y2"],
        "r1": ["x1"], "r2": ["x2"],
    })
    target = arcs("t", {"t": ["v", "x1"], "v": ["a", "x2"]})
    return network, target


def syntactic_cps(sequence):
    return all(y == sequence[-1][1] or any(y == z for z, _ in sequence[i + 1:])
               for i, (_, y) in enumerate(sequence))


@cache
def min_reductions(net):
    """All effective complete sequences of a small network."""
    if len(net.leaves) == 1 and not net.reticulations:
        return ((),)
    return tuple((pick,) + suffix for pick in net.pairs
                 for suffix in min_reductions(net.pick(pick)))


def apply(net, sequence):
    for pick in sequence:
        net = net.pick(pick)
    return net


@cache
def common_minimal(net, target):
    if len(target.leaves) == 1:
        return min_reductions(net)[0]
    if not target.leaves <= net.leaves:
        return None
    for pick in net.pairs:
        suffix = common_minimal(net.pick(pick), target.pick(pick))
        if suffix is not None:
            return (pick,) + suffix
    return None
