"""Synthetic binary networks for the native parsimony relaxations."""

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


@dataclass(frozen=True)
class LadderExample:
    graph: Network
    levels: tuple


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


def stacked_galls(depth, *, diamond=False):
    """Continue below the hybrid. All side leaves are 0 and the last leaf is 1."""
    if depth < 1:
        raise ValueError("expected at least one gall")
    graph = Network([None], [])
    levels = []
    source = graph.root
    for level in range(depth):
        if diamond:
            parents = (graph.add(source), graph.add(source))
            for parent in parents:
                graph.add(parent, label=0)
        else:
            middle = graph.add(source)
            graph.add(middle, label=0)
            parents = (source, middle)
        hybrid = graph.add(*parents)
        levels.append((source, parents, hybrid))
        source = graph.add(hybrid) if level+1 < depth else hybrid
    graph.add(source, label=1)
    return LadderExample(graph, tuple(levels))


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


def zero_relaxation():
    """A binary non-tree-child instance with score 1 and two zero LP optima."""
    graph = Network([None], [])
    u, v = graph.add(graph.root), graph.add(graph.root)
    a, b = graph.add(u, v), graph.add(u, v)
    left = graph.add(a)
    graph.add(left, label=0)
    graph.add(left, label=0)
    graph.add(b, label=1)
    return graph, (a, b, left)
