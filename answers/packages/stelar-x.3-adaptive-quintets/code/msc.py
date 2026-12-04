"""Exact five-taxon topology probabilities under the multispecies coalescent."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod

from trees import Tree, newick


def merge(a, b):
    return (a, b) if first(a) < first(b) else (b, a)


def first(tree):
    while isinstance(tree, tuple):
        tree = tree[0]
    return tree


def forest(states):
    return tuple(sorted(states, key=first))


@cache
def merge_to(states, j):
    if j == len(states):
        return {states: Fraction(1)}
    outcomes = defaultdict(Fraction)
    for a, b in combinations(states, 2):
        after = forest(((set(states) - {a, b}) | {merge(a, b)}))
        for target, probability in merge_to(after, j).items():
            outcomes[target] += probability / comb(len(states), 2)
    return dict(outcomes)


@cache
def survivors(r, j, x):
    rates = [comb(v, 2) for v in range(j, r + 1)]
    return prod(rates[1:]) * sum(
        Fraction(x ** w, prod(v - w for v in rates if v != w)) for w in rates
    )


@cache
def rooted_trees(leaves):
    if len(leaves) == 1:
        return (leaves[0],)
    smaller = leaves[1:]
    return tuple(
        merge(a, b)
        for m in range(len(smaller))
        for tail in combinations(smaller, m)
        for a in rooted_trees((leaves[0], *tail))
        for b in rooted_trees(tuple(leaf for leaf in smaller if leaf not in tail))
    )


def internals(tree):
    if isinstance(tree, tuple):
        yield tree
        for child in tree:
            yield from internals(child)


LOCAL = tuple("01234")
ROOTINGS = rooted_trees(LOCAL)
PATTERN = {tree: Tree.newick(newick(tree)).quintet(LOCAL) for tree in ROOTINGS}
PATTERNS = tuple(sorted(set(PATTERN.values())))
ROOTS_BY_PATTERN = {
    pattern: tuple(tree for tree, outcome in PATTERN.items() if outcome == pattern)
    for pattern in PATTERNS
}


@cache
def msc_vector(topology, coordinates):
    """Probability vector in PATTERNS order; coordinates follow internals()."""
    branch_x = dict(zip(tuple(internals(topology))[1:], coordinates, strict=True))
    if any(not 0 < x < 1 for x in coordinates):
        raise ValueError("branch survival coordinates must lie strictly between 0 and 1")

    def states(node):
        if not isinstance(node, tuple):
            return {(node,): Fraction(1)}
        outcomes = defaultdict(Fraction)
        for (a, pa), (b, pb) in product(*(states(child).items() for child in node)):
            entering = forest(a + b)
            if node == topology:
                counts = [(1, Fraction(1))]
            else:
                counts = [(j, survivors(len(entering), j, branch_x[node]))
                          for j in range(1, len(entering) + 1)]
            for j, pj in counts:
                for result, p in merge_to(entering, j).items():
                    outcomes[result] += pa * pb * pj * p
        return outcomes

    outcomes = defaultdict(Fraction)
    for (tree,), probability in states(topology).items():
        outcomes[PATTERN[tree]] += probability
    return tuple(outcomes[pattern] for pattern in PATTERNS)


def fit_quintet(pattern, observed, grid):
    candidates = ROOTS_BY_PATTERN[pattern]
    points = tuple(product(grid, repeat=3))
    if not points:
        raise ValueError("provide a nonempty grid")

    def score(topology):
        return min(max(abs(p - q) for p, q in zip(observed, msc_vector(topology, point)))
                   for point in points)

    return min(candidates, key=score)
