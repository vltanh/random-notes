"""Synthetic binary networks for checking the pairwise PPS reduction."""

from dataclasses import dataclass


@dataclass
class Network:
    labels: list
    edges: list
    root: int = 0

    def add(self, *parents, label=None):
        vertex = len(self.labels)
        self.labels.append(label)
        self.edges.extend((parent, vertex) for parent in parents)
        return vertex


@dataclass(frozen=True)
class SpineExample:
    graph: Network
    spines: tuple
    hybrids: tuple


def alternating_spine(length):
    """Keep the continuation on the tree spine and all hybrid children as leaves."""
    if length < 1:
        raise ValueError("expected at least one gall")
    graph = Network([None], [])
    spine, hybrids = [], []
    s = graph.root
    for j in range(length):
        t = graph.add(s)
        h = graph.add(s, t)
        leaf = graph.add(h, label=1 - j % 2)
        spine.extend((s, t))
        hybrids.append((h, leaf))
        s = graph.add(t, label=0 if j + 1 == length else None)
    return SpineExample(graph, (tuple(spine),), tuple(hybrids))


def normal_spines(segments):
    """Three tree-only paths and six terminal-hybrid events per segment."""
    if segments < 1:
        raise ValueError("expected at least one segment")
    graph = Network([None], [])
    fork = graph.add(graph.root)
    endpoints = [graph.root, fork, fork]
    spines, hybrids = [[], [], []], []
    for _ in range(segments):
        for i, j in ((0, 1), (0, 2), (1, 2)):
            for state in (0, 1):
                for index in (i, j):
                    endpoints[index] = graph.add(endpoints[index])
                    spines[index].append(endpoints[index])
                hybrid = graph.add(endpoints[i], endpoints[j])
                hybrids.append((hybrid, graph.add(hybrid, label=state)))
    for tip in endpoints:
        graph.add(tip, label=0)
    return SpineExample(graph, tuple(tuple(path) for path in spines), tuple(hybrids))
