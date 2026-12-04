"""Exhaustive checks with a separate recursive cherry-reduction simulator."""

from functools import cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from color_cover import BinaryTree, conflicts, graph_instance, portfolio, two_colors


def restrict(tree, retained):
    if not isinstance(tree, tuple):
        return tree if tree in retained else None
    left, right = (restrict(child, retained) for child in tree)
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def pick(tree, x, y):
    if not isinstance(tree, tuple):
        return tree
    if tree in ((x, y), (y, x)):
        return y
    return tuple(pick(child, x, y) for child in tree)


def apply(tree, moves):
    for x, y in moves:
        tree = pick(tree, x, y)
    return tree


def legal_pairs(tree):
    if isinstance(tree, tuple):
        left, right = tree
        if not isinstance(left, tuple) and not isinstance(right, tuple):
            yield left, right
            yield right, left
        else:
            for child in tree:
                yield from legal_pairs(child)


@cache
def legal_sequences(tree):
    if not isinstance(tree, tuple):
        return ((),)
    return tuple((pair,) + suffix for pair in legal_pairs(tree)
                 for suffix in legal_sequences(pick(tree, *pair)))


@cache
def all_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    trees = []
    for size in range(len(labels) - 1):
        for subset in combinations(labels[1:], size):
            left = (labels[0],) + subset
            right = tuple(v for v in labels if v not in left)
            for a in all_trees(left):
                for b in all_trees(right):
                    trees.append((a, b))
    return tuple(trees)


def bits_from_sequence(index, moves):
    deleted_at = {x: i for i, (x, _) in enumerate(moves)}
    latest, bits = [], {}
    for v, node in enumerate(index.nodes):
        if isinstance(node, tuple):
            a, b = node
            bits[v] = latest[b] > latest[a]
            latest.append(max(latest[a], latest[b]))
        else:
            latest.append(deleted_at.get(node, len(moves)))
    return bits


def check_profiles():
    trees, decisions = 0, 0
    for n in range(1, 6):
        for tree in all_trees(tuple(range(n))):
            trees += 1
            index = BinaryTree(tree)
            requests = []
            for size in range(1, n + 1):
                for subset in combinations(range(n), size):
                    requests.append((restrict(tree, subset),
                                     index.requirements(subset),
                                     index.requirements(subset, survival=True)))
            for moves in legal_sequences(tree):
                full = apply(tree, moves)
                orientation = bits_from_sequence(index, moves)
                canonical, final = index.sequence(orientation)
                assert apply(tree, canonical) == final == full
                for target, ordinary, survival in requests:
                    result = apply(target, moves)
                    assert (not isinstance(result, tuple)) == all(
                        orientation[v] == state for v, state in ordinary.items())
                    assert (result == full) == all(
                        orientation[v] == state for v, state in survival.items())
                    decisions += 2
    return trees, decisions


def color_graph(n, edges, budget):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    order = sorted(range(n), key=lambda v: -len(neighbors[v]))
    coloring = [-1] * n

    def search(i):
        if i == n:
            return list(coloring)
        v = order[i]
        banned = {coloring[w] for w in neighbors[v]}
        for color in range(budget):
            if color not in banned:
                coloring[v] = color
                result = search(i + 1)
                if result is not None:
                    return result
        coloring[v] = -1
        return None

    return search(0)


def check_graphs():
    count, reconstructions = 0, 0
    for n in range(6):
        possible = tuple(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = {edge for i, edge in enumerate(possible) if mask & (1 << i)}
            count += 1
            for k in range(n + 1):
                proper = color_graph(n, edges, k)
                if proper is not None:
                    break
            for perfect in (False, True):
                tree, targets = graph_instance(range(n), edges, perfect=perfect)
                index = BinaryTree(tree)
                profiles = [index.requirements(target) for target in targets]
                assert conflicts(profiles) == edges
                colored = two_colors(profiles)
                assert (colored is not None) == (k <= 2)
                if colored is not None:
                    assert all(colored[a] != colored[b] for a, b in edges)
                rows = portfolio(index, profiles, proper)
                assert len(rows) == k
                for target in targets:
                    restricted = restrict(tree, target)
                    assert any(not isinstance(apply(restricted, moves), tuple) for moves in rows)
                reconstructions += 1
    return count, reconstructions


if __name__ == "__main__":
    trees, decisions = check_profiles()
    graphs, reconstructions = check_graphs()
    print(f"Checked {decisions} ordinary and survival decisions across {trees} binary trees.")
    print(f"Checked {graphs} graphs and {reconstructions} reconstructed optimal portfolios.")
