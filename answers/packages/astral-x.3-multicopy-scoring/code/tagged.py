"""Compile fixed, rooted duplication/speciation tags into sparse color events."""

from itertools import permutations
from math import comb
import re


COLORS = tuple(permutations(range(3)))
ZERO = (0, 0, 0)


def parse(text, mapping=None, tagged=True):
    """Read binary Newick with optional lengths and D tags on duplications."""
    mapping = mapping or {}
    tokens = re.findall(r"[^(),:;\s]+|[(),:;]", text)
    cursor = 0
    children, labels, tags = [], [], []

    def visit():
        nonlocal cursor
        u = len(children)
        children.append(())
        labels.append(None)
        tags.append(None)
        if tokens[cursor] == "(":
            cursor += 1
            left = visit()
            if tokens[cursor] != ",":
                raise ValueError("expected a binary Newick tree")
            cursor += 1
            right = visit()
            if tokens[cursor] != ")":
                raise ValueError("expected a binary Newick tree")
            cursor += 1
            children[u] = (left, right)
            tag = "S"
            if cursor < len(tokens) and tokens[cursor] not in "),:;":
                tag = tokens[cursor]
                cursor += 1
            if tagged and tag not in ("D", "S"):
                raise ValueError("internal tags must be D, S, or absent for speciation")
            tags[u] = tag
        else:
            label = tokens[cursor]
            if label in "(),:;" or "'" in label or '"' in label:
                raise ValueError("expected a plain unquoted leaf label")
            labels[u] = mapping.get(label, label)
            cursor += 1
        if cursor < len(tokens) and tokens[cursor] == ":":
            cursor += 2
            if cursor > len(tokens) or tokens[cursor - 1] in "(),:;":
                raise ValueError("missing branch length")
        return u

    try:
        visit()
    except IndexError as error:
        raise ValueError("incomplete Newick tree") from error
    if tokens[cursor:] not in ([], [";"]):
        raise ValueError("unexpected trailing Newick tokens")
    return children, labels, tags


def lca_corrections(children, labels):
    """Offline LCA for consecutive same-species leaves in left-to-right order."""
    previous = {}
    queries = [[] for _ in children]
    for u, name in enumerate(labels):
        if name is None:
            continue
        if name in previous:
            v = previous[name]
            queries[u].append(v)
            queries[v].append(u)
        previous[name] = u

    dsu = list(range(len(children)))
    ancestor = dsu.copy()
    joined_size = [1] * len(children)
    black = [False] * len(children)
    corrections = [[] for _ in children]

    def find(u):
        while u != dsu[u]:
            dsu[u] = dsu[dsu[u]]
            u = dsu[u]
        return u

    stack = [(0, -1, False)]
    while stack:
        node, parent, done = stack.pop()
        if not done:
            stack.append((node, parent, True))
            stack.extend((child, node, False) for child in reversed(children[node]))
            continue
        black[node] = True
        for sibling_occurrence in queries[node]:
            if black[sibling_occurrence]:
                common = ancestor[find(sibling_occurrence)]
                corrections[common].append(labels[sibling_occurrence])
        if parent >= 0:
            first, second = find(node), find(parent)
            if joined_size[first] < joined_size[second]:
                first, second = second, first
            dsu[second] = first
            joined_size[first] += joined_size[second]
            ancestor[first] = parent
    return corrections


def plus(a, b):
    return a[0] + b[0], a[1] + b[1], a[2] + b[2]


class PackedGene:
    def __init__(self, children, labels, tags):
        self.children = children
        self.labels = labels
        self.tags = tags
        self.corrections = lca_corrections(children, labels)
        self.species = frozenset(label for label in labels if label is not None)
        sizes = self.inside(dict.fromkeys(self.species, 0))
        for node, kids in enumerate(children):
            if kids and tags[node] == "S":
                left, right = kids
                if sizes[node][0] != sizes[left][0] + sizes[right][0]:
                    raise ValueError("a speciation tag separates overlapping species sets")

    def inside(self, colors):
        counts = [ZERO] * len(self.children)
        for u in range(len(self.children) - 1, -1, -1):
            kids = self.children[u]
            if kids:
                left, right = kids
                v = list(plus(counts[left], counts[right]))
                for name in self.corrections[u]:
                    v[colors[name]] -= 1
            else:
                v = [0, 0, 0]
                v[colors[self.labels[u]]] = 1
            counts[u] = tuple(v)
        return counts

    def intersections(self, colors):
        inside = self.inside(colors)
        outside = [ZERO] * len(self.children)
        for u, kids in enumerate(self.children):
            if not kids:
                continue
            left, right = kids
            if self.tags[u] == "S":
                yield u, inside[left], inside[right], outside[u]
                outside[left] = plus(outside[u], inside[right])
                outside[right] = plus(outside[u], inside[left])
            else:
                outside[left] = outside[right] = outside[u]

    def weight(self, colors):
        return sum(local_weight(left, right, exterior)
                   for _, left, right, exterior in self.intersections(colors))


def local_weight(left, right, outside):
    """ASTRAL-Pro unweighted species-equivalence classes anchored once."""
    balanced = sum(comb(left[i], 2) * right[j] * right[k]
                   for i, j, k in COLORS if j < k)
    unbalanced = sum((comb(left[i], 2) * right[j] + comb(right[i], 2) * left[j])
                     * outside[k] for i, j, k in COLORS)
    return balanced + unbalanced
