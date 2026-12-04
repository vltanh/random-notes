"""Verify allowed topologies, rational feasibility, and independent LP/MIP values."""

from fractions import Fraction as F
from math import isclose
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from instances import alternating_spine, normal_spines, stacked_galls, zero_relaxation
from native_models import assignment_ladder, assignment_spines, incoming, pps, sps, states


def check_topology(graph, normal=False, simplex=False, tree_child=True):
    parents = incoming(graph)
    children = [[] for _ in graph.labels]
    for u, v in graph.edges:
        assert u < v
        children[u].append(v)
    assert len(children[graph.root]) == 2
    reachable = [set() for _ in graph.labels]
    for v in reversed(range(len(graph.labels))):
        if graph.labels[v] is not None:
            assert len(parents[v]) == 1 and not children[v]
        elif v != graph.root:
            assert (len(parents[v]), len(children[v])) in {(1, 2), (2, 1)}
        if children[v] and tree_child:
            assert any(len(parents[w]) == 1 for w in children[v])
        if simplex and len(parents[v]) == 2:
            assert graph.labels[children[v][0]] is not None
        for w in children[v]:
            reachable[v].update(reachable[w] | {w})
    assert len(reachable[graph.root]) == len(graph.labels)-1
    if normal:
        for sources in parents:
            if len(sources) == 2:
                u, w = sources
                assert u not in reachable[w] and w not in reachable[u]


def check_temporal(graph):
    parents = incoming(graph)
    disjoint = list(range(len(graph.labels)))

    def find(v):
        while v != disjoint[v]:
            v = disjoint[v]
        return v

    for u, v in graph.edges:
        if len(parents[v]) == 2:
            disjoint[find(u)] = find(v)
    groups = {find(v) for v in range(len(graph.labels))}
    children = {v: set() for v in groups}
    counts = dict.fromkeys(groups, 0)
    for u, v in graph.edges:
        if len(parents[v]) == 1:
            source, target = find(u), find(v)
            if target not in children[source]:
                children[source].add(target)
                counts[target] += 1
    ready = [v for v in groups if counts[v] == 0]
    visited = 0
    while ready:
        v = ready.pop()
        visited += 1
        for w in children[v]:
            counts[w] -= 1
            if counts[w] == 0:
                ready.append(w)
    assert visited == len(groups)


def main():
    exact_certificates = 0
    independent = 0
    for length in range(2, 25):
        example = alternating_spine(length)
        graph = example.graph
        check_topology(graph, simplex=True)
        pairs, switches = assignment_spines(example)
        for program, state, retic in ((pps(graph), states(pairs, "a"), {}),
                                      (sps(graph), states(pairs, "x"), switches)):
            assert program.certificate(state, retic) == F(1, 2)
            exact_certificates += 1
            if length <= 11:
                assert isclose(program.solve(False), 0.5, abs_tol=1e-9)
                assert isclose(program.solve(True), (length+1)//2, abs_tol=1e-9)
                independent += 2
    for segments in range(1, 13):
        example = normal_spines(segments)
        graph = example.graph
        check_topology(graph, normal=True, simplex=True)
        check_temporal(graph)
        pairs, switches = assignment_spines(example)
        for program, state, retic in ((pps(graph), states(pairs, "a"), {}),
                                      (sps(graph), states(pairs, "x"), switches)):
            assert program.certificate(state, retic) == F(3, 2)
            exact_certificates += 1
            if segments <= 4:
                assert isclose(program.solve(False), 1.5, abs_tol=1e-9)
                assert segments-1e-9 <= program.solve(True) <= segments+2+1e-9
                independent += 2
    for depth in range(1, 25):
        for diamond in (False, True):
            example = stacked_galls(depth, diamond=diamond)
            graph = example.graph
            check_topology(graph, normal=diamond)
            if diamond:
                check_temporal(graph)
            program = pps(graph)
            expected = F(2 if diamond else 1, 2**depth)
            assert program.certificate(states(assignment_ladder(example), "a")) == expected
            exact_certificates += 1
            if depth <= 11:
                assert isclose(program.solve(False), float(expected), abs_tol=1e-9)
                assert isclose(program.solve(True), 1, abs_tol=1e-9)
                independent += 2
    graph, (h0, h1, left) = zero_relaxation()
    check_topology(graph, tree_child=False)
    pairs = {v: (F(1, 2), F(1, 2)) for v in range(len(graph.labels))}
    for v, label in enumerate(graph.labels):
        if label is not None:
            pairs[v] = (int(label == 0), int(label == 1))
    pairs[h0] = pairs[left] = (1, 0)
    pairs[h1] = (0, 1)
    switches = {("y", u, v): F(1, 2) for u, v in graph.edges if v in {h0,h1}}
    for program, state, retic in ((pps(graph), states(pairs, "a"), {}),
                                  (sps(graph), states(pairs, "x"), switches)):
        assert program.certificate(state, retic) == 0
        assert program.solve(False) == 0 and program.solve(True) == 1
        exact_certificates += 1
        independent += 2
    print(f"Verified {exact_certificates} exact LP witnesses and {independent} independent solver optima.")


if __name__ == "__main__":
    main()
