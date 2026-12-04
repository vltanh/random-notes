"""Validate exact likelihoods after cuts, links, NNI, SPR and data edits."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from dynamic_likelihood import DynamicLikelihood
from cluster import join


def transition(states, rng):
    rows = []
    for _ in range(states):
        weights = [rng.randrange(5) for _ in range(states)]
        if not any(weights):
            weights[0] = 1
        denominator = sum(weights)
        rows.append(tuple(Fraction(weight, denominator) for weight in weights))
    return tuple(rows)


def vector(states, rng):
    allowed = rng.randrange(1, 1 << states)
    return tuple(int(allowed & (1 << state) != 0) for state in range(states))


def rooted_tree(count, rng):
    active = list(range(count))
    parents = {}
    for label in range(count, 2 * count - 1):
        a, b = rng.sample(active, 2)
        parents[a] = parents[b] = label
        active.remove(a)
        active.remove(b)
        active.append(label)
    return active[0], parents


def caterpillar(count):
    parents = {0: count, 1: count}
    for index in range(2, count):
        parent = count + index - 1
        parents[index] = parents[parent - 1] = parent
    return 2 * count - 2, parents


class LiteralForest:
    def __init__(self, parents, unary, matrices):
        self.parent = dict(parents)
        self.unary = dict(unary)
        self.matrix = dict(matrices)
        self.children = {node: set() for node in unary}
        for child, parent in parents.items():
            self.children[parent].add(child)

    def root(self, node):
        while node in self.parent:
            node = self.parent[node]
        return node

    def descendants(self, node):
        order = [node]
        for current in order:
            order.extend(sorted(self.children[current]))
        return order

    def prune(self, node):
        root = self.root(node)
        order = self.descendants(root)
        messages = {}
        for current in reversed(order):
            values = self.unary[current]
            for child in self.children[current]:
                message = tuple(sum(a * b for a, b in zip(row, messages[child], strict=True))
                                for row in self.matrix[child])
                values = tuple(a * b for a, b in zip(values, message, strict=True))
            messages[current] = values
        return sum(messages[root])

    def exhaustive(self, node):
        root = self.root(node)
        order = self.descendants(root)
        r = len(self.unary[root])
        total = 0
        for pattern in product(range(r), repeat=len(order)):
            assignment = dict(zip(order, pattern, strict=True))
            weight = 1
            for vertex, state in assignment.items():
                weight *= self.unary[vertex][state]
                if vertex != root:
                    weight *= self.matrix[vertex][assignment[self.parent[vertex]]][state]
            total += weight
        return total


class Experiment:
    def __init__(self, states, parents, unary, matrices):
        self.cache = DynamicLikelihood(states)
        self.literal = LiteralForest(parents, unary, matrices)
        self.tests = Counter()
        for node, weights in unary.items():
            self.cache.add_vertex(node, weights)
        for child, parent in parents.items():
            self.cache.link(parent, child, matrices[child])

    def check(self, vertex, exhaustive=False):
        obtained = self.cache.likelihood(vertex)
        assert obtained == self.literal.prune(vertex)
        self.tests["full_pruning_comparisons"] += 1
        if exhaustive:
            assert obtained == self.literal.exhaustive(vertex)
            self.tests["exhaustive_state_sums"] += 1

    def cut(self, child):
        parent = self.literal.parent.pop(child)
        self.literal.children[parent].remove(child)
        previous = self.literal.matrix.pop(child)
        assert self.cache.cut(child) == (parent, previous)

    def link(self, parent, child, matrix):
        self.cache.link(parent, child, matrix)
        self.literal.parent[child] = parent
        self.literal.children[parent].add(child)
        self.literal.matrix[child] = matrix

    def change_unary(self, vertex, unary):
        self.cache.set_unary(vertex, unary)
        self.literal.unary[vertex] = unary

    def change_edge(self, child, matrix):
        self.cache.set_transition(child, matrix)
        self.literal.matrix[child] = matrix

    def nni(self, node, moved, sibling, first, second):
        parent = self.literal.parent[node]
        self.cut(moved)
        self.cut(sibling)
        self.link(parent, moved, first)
        self.link(node, sibling, second)
        self.tests["nni"] += 1

    def spr(self, moved, target, matrices, check_detached=True):
        parent = self.literal.parent[moved]
        above = self.literal.parent[parent]
        sibling, = self.literal.children[parent] - {moved}
        if sibling != target:
            self.tests["topology_changing_spr"] += 1
        self.cut(moved)
        self.cut(sibling)
        self.cut(parent)
        self.link(above, sibling, matrices[0])
        if check_detached:
            self.check(moved)
            self.check(above)
        target_parent = self.literal.parent[target]
        self.cut(target)
        self.link(target_parent, parent, matrices[1])
        self.link(parent, target, matrices[2])
        self.link(parent, moved, matrices[3])
        self.tests["spr"] += 1


def rational_checks():
    rng = random.Random(70615)
    results = Counter()
    for leaves in (4, 6, 9, 14):
        for states in (2, 3, 4):
            for sample in range(4):
                root, parents = rooted_tree(leaves, rng)
                unary = {v: vector(states, rng) if v < leaves else (1,) * states
                         for v in range(2 * leaves - 1)}
                denominator = states * (states + 1) // 2
                unary[root] = tuple(Fraction(i, denominator) for i in range(1, states + 1))
                matrices = {v: transition(states, rng) for v in parents}
                experiment = Experiment(states, parents, unary, matrices)
                experiment.check(root, exhaustive=(leaves == 4 and states <= 3))
                for step in range(24):
                    literal = experiment.literal
                    if step % 4 == 0:
                        node = rng.choice(sorted(v for v in literal.parent if literal.children[v]))
                        parent = literal.parent[node]
                        moved = rng.choice(sorted(literal.children[node]))
                        sibling, = literal.children[parent] - {node}
                        experiment.nni(node, moved, sibling, transition(states, rng),
                                       transition(states, rng))
                    elif step % 4 == 1:
                        moved = rng.choice(sorted(v for v, p in literal.parent.items() if p != root))
                        parent = literal.parent[moved]
                        disallowed = set(literal.descendants(moved)) | {parent}
                        target = rng.choice(sorted(set(literal.parent) - disallowed))
                        matrices = [transition(states, rng) for _ in range(4)]
                        experiment.spr(moved, target, matrices)
                    elif step % 4 == 2:
                        leaf = rng.randrange(leaves)
                        if step == 2:
                            experiment.change_unary(leaf, (0,) * states)
                            experiment.check(root)
                            assert experiment.cache.likelihood(root) == 0
                            experiment.tests["zero_emission_cases"] += 1
                        experiment.change_unary(leaf, vector(states, rng))
                        experiment.tests["unary_changes"] += 1
                    else:
                        child = rng.choice(sorted(literal.parent))
                        experiment.change_edge(child, transition(states, rng))
                        experiment.tests["transition_changes"] += 1
                    experiment.check(rng.randrange(2 * leaves - 1),
                                     exhaustive=(leaves == 4 and states <= 3 and step < 4))
                results.update(experiment.tests)
    return results


def structural_work():
    rows = []
    for leaves in (64, 256, 1024):
        rng = random.Random(277 + leaves)
        root, parents = caterpillar(leaves)
        matrix = ((1, 0), (0, 1))
        unary = {v: (1, 1) for v in range(2 * leaves - 1)}
        experiment = Experiment(2, parents, unary, {v: matrix for v in parents})
        experiment.cache.work.clear()
        rebuild = 0
        moves = 96
        for _ in range(moves):
            literal = experiment.literal
            internal = sorted(v for v in literal.parent if literal.children[v])
            node = rng.choice(internal)
            parent = literal.parent[node]
            prune_witness = parent
            rebuild += 1
            while prune_witness in literal.parent:
                rebuild += 1
                prune_witness = literal.parent[prune_witness]
            moved = rng.choice(sorted(literal.children[node]))
            sibling, = literal.children[parent] - {node}
            experiment.nni(node, moved, sibling, matrix, matrix)
            assert experiment.cache.likelihood(root) == 2
        rows.append({
            "taxa": leaves, "moves": moves,
            "ancestor_chain_vertices": rebuild,
            "cache_matrix_products": experiment.cache.work["matrix_products"],
            "cache_node_refreshes": experiment.cache.work["node_refreshes"],
        })
    return rows



def verify_cluster_joins():
    rng = random.Random(125)
    tests = 0
    for states in (2, 3, 4):
        for _ in range(12):
            # Two-edge path clusters share the state at vertex 2.
            factors = [transition(states, rng) for _ in range(4)]
            pairs = [tuple(p) for p in product(range(states), repeat=2)]
            left_pieces = [((i, i + 1), {p: factors[i][p[0]][p[1]] for p in pairs})
                           for i in range(2)]
            right_pieces = [((i, i + 1), {p: factors[i][p[0]][p[1]] for p in pairs})
                            for i in range(2, 4)]
            left = join(*left_pieces, (0, 2), states)
            right = join(*right_pieces, (2, 4), states)
            for size in range(3):
                for boundary in combinations((0, 2, 4), size):
                    _, result = join(left, right, boundary, states)
                    literal = Counter()
                    for a in product(range(states), repeat=5):
                        weight = 1
                        for i in range(4):
                            weight *= factors[i][a[i]][a[i + 1]]
                        literal[tuple(a[v] for v in boundary)] += weight
                    assert result == dict(literal)
                    tests += 1
    return tests


if __name__ == "__main__":
    totals = dict(rational_checks())
    totals["boundary_tensor_joins"] = verify_cluster_joins()
    totals["structural_work_counts"] = structural_work()
    print(json.dumps(totals, indent=2, sort_keys=True))
