"""Independent reachability, literal closure and exhaustive small checks."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from generator import minimum_tree_generator, tree_from_full_order


def ancestor_paths(tree):
    paths = {}

    def visit(node, path):
        if isinstance(node, str):
            paths[node] = path
        else:
            for i, child in enumerate(node):
                visit(child, (*path, i))

    visit(tree, ())
    return paths


def full_order(paths):
    labels = [(a,) for a in sorted(paths)] + list(combinations(sorted(paths), 2))
    depths = {}
    for p in labels:
        left, right = (paths[p[0]], paths[p[-1]])
        size = next((i for i, values in enumerate(zip(left, right)) if values[0] != values[1]),
                    min(len(left), len(right)))
        depths[p] = left[:size]
    order = {(p, q) for p in labels for q in labels if depths[p][:len(depths[q])] == depths[q]}
    return order, depths


def reachable(rel, diagonals):
    domain = {p for entry in rel for p in entry} | diagonals
    predecessors = {p: {p} for p in domain}
    for p, q in rel:
        predecessors[q].add(p)
    for m in domain:
        for q in domain:
            if m in predecessors[q]:
                predecessors[q].update(predecessors[m])
    return predecessors


def literal_plus(rel, diagonals):
    predecessors = reachable(rel, diagonals)
    while True:
        old_size = sum(map(len, predecessors.values()))
        for q, sources in predecessors.items():
            endpoint_union = set().union(*map(set, sources))
            sources.update(p for p in predecessors if set(p) <= endpoint_union)
            for middle in tuple(sources):
                sources.update(predecessors[middle])
        if sum(map(len, predecessors.values())) == old_size:
            return {(p, q) for q, sources in predecessors.items() for p in sources}


@lru_cache(maxsize=None)
def shapes(n):
    if n == 1:
        return ((),)
    known = [(m, shape) for m in range(1, n) for shape in shapes(m)]

    def collections(remainder, start):
        if not remainder:
            yield ()
        for i in range(start, len(known)):
            count, shape = known[i]
            if count > remainder:
                break
            for children in collections(remainder - count, i):
                yield shape, *children

    return tuple(collections(n, 0))


def label_shape(shape):
    leaves = iter(map(str, range(100)))

    def label(node):
        return tuple(map(label, node)) if node else next(leaves)

    return label(shape)


def random_tree(n, rng):
    trees = list(map(str, range(n)))
    while len(trees) > 1:
        selected = sorted(rng.sample(range(len(trees)), rng.randint(2, min(5, len(trees)))))
        children = tuple(trees.pop(i) for i in reversed(selected))
        trees.append(children)
    return trees[0]


def verify_tree(tree, counts):
    paths = ancestor_paths(tree)
    order, depths = full_order(paths)
    diagonals = {(x,) for x in paths}
    gen = minimum_tree_generator(tree)
    cherry_count = sum(len(p) == 2 and sum(v[:len(q)] == q for v in paths.values()) == 2
                       for p, q in depths.items())
    leaf_count = len(paths)
    expected = ((leaf_count * (leaf_count - 1)) // 2 - cherry_count
                if leaf_count >= 3 else int(leaf_count == 2))
    assert gen <= order and len(gen) == expected
    reached = reachable(gen, diagonals)
    for p, q in gen:
        assert (q in reached[p]) == (depths[p] == depths[q])
    counts["raw_realization_arc_checks"] += len(gen)
    assert literal_plus(gen, diagonals) == order
    parsed = tree_from_full_order(paths, sorted(order))
    assert full_order(ancestor_paths(parsed))[0] == order
    assert len(minimum_tree_generator(parsed)) == expected
    counts["tree_closure_and_order_input_checks"] += 1

    if leaf_count <= 3:
        possible = order - {(d, d) for d in diagonals}
        for size in range(len(gen)):
            for smaller in combinations(sorted(possible), size):
                assert literal_plus(smaller, diagonals) != order
                counts["strictly_smaller_subsets_checked"] += 1


def network_example(n, counts):
    """Full order equivalent to cluster containment in the pair-cluster network."""
    leaves = tuple(map(str, range(n)))
    labels = [(x,) for x in leaves] + list(combinations(leaves, 2))
    root_pair = leaves[:2]
    clusters = {p: frozenset(p) if p != root_pair else frozenset(leaves) for p in labels}
    order = {(p, q) for p in labels for q in labels if clusters[p] <= clusters[q]}
    small = [p for p in labels if len(p) == 2 and p != root_pair]
    assert max(len(set(edge).intersection(small)) for edge in order) == 1
    generation = {(p, root_pair) for p in small}
    assert literal_plus(generation, {(x,) for x in leaves}) == order
    assert len(generation) == len(labels) - n - 1
    counts["reticulate_fixtures"] += 1


if __name__ == "__main__":
    counts = Counter()
    for n in range(1, 9):
        for shape in shapes(n):
            verify_tree(label_shape(shape), counts)
    for tree in (("a",), ((("a",), "b"),), (("a", "b"), (("c",), ("d",)))):
        verify_tree(tree, counts)
    rng = random.Random(262110)
    for _ in range(100):
        verify_tree(random_tree(rng.randint(4, 18), rng), counts)
    for n in range(3, 13):
        network_example(n, counts)
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
