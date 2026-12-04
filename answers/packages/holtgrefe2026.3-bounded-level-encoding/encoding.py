"""Recover the ordered leaf decoration of a marked semi-directed generator."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import chain, combinations, permutations, product
import json
from pathlib import Path


@dataclass(frozen=True)
class Generator:
    edges: tuple
    terminal: dict
    words: tuple

    @classmethod
    def load(cls, data):
        return cls(tuple(map(tuple, data["edges"])),
                   {int(v): leaf for v, leaf in data["terminal"].items()},
                   tuple(map(tuple, data["words"])))

    @property
    def labels(self):
        return set(self.terminal.values()).union(*self.words)

    def restricted(self, leaves):
        """Filter words when the restriction preserves this same generator."""
        if not set(self.terminal.values()) <= leaves:
            raise ValueError("A reticulation-side leaf is missing")
        return Generator(self.edges, self.terminal,
                         tuple(tuple(x for x in word if x in leaves) for word in self.words))

    def incident(self):
        """Store each edge's orientation and marker order seen from each end."""
        graph = defaultdict(list)
        for (a, b, directed), word in zip(self.edges, self.words, strict=True):
            graph[a].append((b, 1 if directed else 0, word))
            graph[b].append((a, -1 if directed else 0, word[::-1]))
        return graph

    def reversing_edge(self):
        """The center edge, when present, of the reticulation-free tree."""
        graph = self.incident()
        undiscovered = set(graph)
        while undiscovered:
            root = undiscovered.pop()
            stack = [root]
            component = {root}
            while stack:
                for other, direction, _ in graph[stack.pop()]:
                    if direction == 0 and other in undiscovered:
                        undiscovered.remove(other)
                        component.add(other)
                        stack.append(other)
            if any(sum(direction == -1 for _, direction, _ in graph[v]) == 2
                   for v in component):
                continue
            neighbors = {v: {u for u, d, _ in graph[v] if d == 0} for v in component}
            while len(neighbors) > 2:
                fringe = {v for v, adjacent in neighbors.items() if len(adjacent) == 1}
                if not fringe:
                    raise ValueError("The undirected source component must be a tree")
                neighbors = {v: adjacent - fringe for v, adjacent in neighbors.items()
                             if v not in fringe}
            return frozenset(neighbors) if len(neighbors) == 2 else frozenset()
        raise ValueError("The generator lacks an undirected source component")

    def markers(self):
        center = self.reversing_edge()
        selected = set(self.terminal.values())
        for (a, b, directed), word in zip(self.edges, self.words, strict=True):
            if word:
                selected.add(word[0])
            if not directed and frozenset((a, b)) == center and len(word) >= 2:
                selected.add(word[-1])
        if len(selected) < 3:
            selected.update(sorted(self.labels - selected)[:3 - len(selected)])
        return selected


def core_alignment(first, second):
    """Find a decorated generator isomorphism, mapping second into first."""
    graphs = (first.incident(), second.incident())
    structures = (first, second)
    colors = tuple({v: (shape.terminal.get(v, ""), len(graph[v]))
                    for v in graph} for shape, graph in zip(structures, graphs, strict=True))
    while True:
        signatures = tuple({v: (colors[i][v], tuple(sorted(
            (direction, word, colors[i][other]) for other, direction, word in graph[v])))
            for v in graph} for i, graph in enumerate(graphs))
        ordered = sorted(set(signatures[0].values()) | set(signatures[1].values()))
        ids = {value: i for i, value in enumerate(ordered)}
        new = tuple({v: ids[signature] for v, signature in row.items()} for row in signatures)
        if Counter(new[0].values()) != Counter(new[1].values()):
            raise ValueError("Incompatible marked generator graphs")
        if new == colors:
            break
        colors = new
    classes = tuple({c: sorted(v for v in row if row[v] == c) for c in sorted(set(row.values()))}
                    for row in colors)

    def edge_inventory(graph, convert):
        return Counter((convert[v], convert[u], direction, word)
                       for v in graph for u, direction, word in graph[v])

    expected = edge_inventory(graphs[0], {v: v for v in graphs[0]})
    source_vertices = [v for same_color in classes[1].values() for v in same_color]
    for choices in product(*(permutations(group) for group in classes[0].values())):
        target_vertices = [v for group in choices for v in group]
        mapping = dict(zip(source_vertices, target_vertices, strict=True))
        if edge_inventory(graphs[1], mapping) == expected:
            return mapping
    raise ValueError("No label-preserving isomorphism of the marked generators")


def read_order(anchor, sample):
    """Align sample words on the labelled, occupied sides of the anchor."""
    labels = anchor.labels
    mapping = core_alignment(anchor, sample.restricted(labels))
    known_sides = {marker: i for i, word in enumerate(anchor.words) for marker in word}
    words = [None] * len(anchor.words)
    for (a, b, _), word in zip(sample.edges, sample.words, strict=True):
        if not word:
            continue
        markers = [x for x in word if x in labels]
        if not markers:
            raise ValueError("An occupied side has no marker")
        i = known_sides[markers[0]]
        if mapping[a] != anchor.edges[i][0]:
            word = word[::-1]
        words[i] = word
    return tuple(word or () for word in words)


def recover(anchor, labels, observe):
    """Reconstruct using queries on all anchor extensions by at most two leaves."""
    extras = sorted(set(labels) - anchor.labels)
    allocated = [set(word) for word in anchor.words]
    precedes = [Counter() for _ in anchor.words]
    for group in chain(combinations(extras, 1), combinations(extras, 2)):
        words = read_order(anchor, observe(anchor.labels | set(group)))
        for i, word in enumerate(words):
            allocated[i].update(word)
            for left, right in combinations(word, 2):
                precedes[i][left, right] = 1
    result = []
    for i, leaves in enumerate(allocated):
        for left, right in combinations(anchor.words[i], 2):
            precedes[i][left, right] = 1
        ranks = Counter(right for _, right in precedes[i])
        if sorted(ranks[x] for x in leaves) != list(range(len(leaves))):
            raise ValueError("Incompatible source-edge words")
        result.append(tuple(sorted(leaves, key=ranks.__getitem__)))
    return Generator(anchor.edges, anchor.terminal, tuple(result))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    args = parser.parse_args()
    graph = Generator.load(json.loads(args.example.read_text()))
    markers = graph.markers()
    anchor = graph.restricted(markers)
    recovered = recover(anchor, graph.labels, graph.restricted)
    print(json.dumps({"markers": sorted(markers), "edge_words": recovered.words}, indent=2))


if __name__ == "__main__":
    main()
