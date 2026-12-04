"""Exact smallest generators of the full LCA order of a rooted tree."""
from itertools import combinations, product


def label(a, b):
    return tuple(sorted({a, b}))


def tree_groups(tree):
    """Return leaves and cross-child pair groups, indexed by their clusters."""
    groups = {}

    def collect(subtree):
        if isinstance(subtree, str):
            return (subtree,)
        if not subtree:
            raise ValueError("an internal vertex requires children")
        if len(subtree) == 1:
            return collect(subtree[0])
        children = tuple(collect(child) for child in subtree)
        cluster_leaves = tuple(x for child in children for x in child)
        cluster = frozenset(cluster_leaves)
        if len(cluster) != len(cluster_leaves):
            raise ValueError("leaf labels must be unique")
        pairs = [label(a, b) for left, right in combinations(children, 2)
                 for a, b in product(left, right)]
        groups[cluster] = children, pairs
        return cluster_leaves

    return collect(tree), groups


def minimum_tree_generator(tree):
    """Construct an optimum from a tree given as nested arrays and leaf names."""
    leaves, groups = tree_groups(tree)
    if len(leaves) == 2:
        pair = tuple(sorted(leaves))
        return {(pair, pair)}

    selected = set()
    for cluster, (children, pairs) in groups.items():
        cherries = [child for child in children if len(child) == 2]
        if len(cluster) == 2:
            continue
        if len(cluster) == 3 and cherries:
            cherry = tuple(sorted(cherries[0]))
            selected.update((cherry, pair) for pair in pairs)
            continue

        skipped = {}
        if cherries and len(cherries) < len(children):
            anchor = min(next(child for child in children if len(child) != 2))
            for child in cherries:
                cherry = tuple(sorted(child))
                skipped[label(cherry[0], anchor)] = cherry
        elif cherries:
            first, second, *rest = [tuple(sorted(child)) for child in cherries]
            for cherry in (second, *rest):
                skipped[label(cherry[0], first[0])] = cherry
            skipped[label(first[1], second[1])] = first

        cycle = [pair for pair in pairs if pair not in skipped]
        selected.update(zip(cycle, cycle[1:] + cycle[:1], strict=True))
        selected.update((source, target) for target, source in skipped.items())
    return selected


def tree_from_full_order(leaves, comparisons):
    """Recover the cluster hierarchy from a promised full tree LCA relation."""
    leaves = frozenset(leaves)
    if not leaves:
        raise ValueError("at least one leaf is required")
    masks = {}
    for p, q in comparisons:
        if len(p) == 1:
            masks.setdefault(tuple(sorted(q)), set()).update(p)
    clusters = {frozenset(mask) for mask in masks.values()}
    if leaves not in clusters or not all(frozenset({x}) in clusters for x in leaves):
        raise ValueError("missing diagonal information from the full tree order")

    increasing = sorted(clusters, key=lambda c: (len(c), sorted(c)))
    children = {c: [] for c in increasing}
    for i, cluster in enumerate(increasing[:-1]):
        parent = next(c for c in increasing[i + 1:] if cluster < c)
        children[parent].append(cluster)

    def render(cluster):
        if len(cluster) == 1:
            return next(iter(cluster))
        return [render(c) for c in children[cluster]]

    return render(leaves)
