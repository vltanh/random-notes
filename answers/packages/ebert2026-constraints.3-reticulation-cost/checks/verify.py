#!/usr/bin/env python3
"""Check cost witnesses and a small exhaustive normal-network obstruction."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from ordinal_layers import Dag, construct, costs, merge_certificates, native_constraints


def verify_layouts():
    profiles = [widths for h in range(1, 5) for widths in product(range(1, 5), repeat=h)]
    profiles += [(3, 1, 4, 2, 5), (7,), (1, 1, 1, 1, 1), (2, 2, 2, 2, 2)]
    for widths in profiles:
        bound = costs(widths)
        required, forbidden = native_constraints(widths)
        assert len(required) == sum(widths) + sum(a * b for a, b in zip(widths, widths[1:]))
        assert len(forbidden) == sum(w * (w - 1) for w in widths)
        for mode in ('binary', 'binary-normal', 'nonbinary-normal'):
            graph = construct(widths, mode)
            dag = Dag(graph)
            certificate = merge_certificates(dag, widths)
            assert dag.shortcut_free()
            assert dag.excess() == bound.unrestricted_excess
            assert sum(entry['excess'] for entry in certificate) == dag.excess()
            labels = {u for u, children in graph.items() if not children}
            expected = 1 + sum(widths)
            if mode == 'nonbinary-normal':
                assert dag.tree_child()
                assert dag.reticulation_vertices() == bound.unrestricted_reticulate_vertices
            else:
                assert dag.binary()
                assert dag.reticulation_vertices() == bound.binary_reticulations
                assert dag.level() == bound.binary_level
            if mode == 'binary-normal':
                expected += bound.normal_extra_leaves
                assert dag.tree_child()
                witnesses = {leaf for entry in certificate for leaf in entry['guard_witnesses'].values()}
                assert witnesses == set(range(1 + sum(widths), expected))
            assert labels == set(range(expected))
        if bound.normal_extra_leaves:
            try:
                construct(widths, 'binary-normal', bound.normal_extra_leaves - 1)
            except ValueError:
                pass
            else:
                raise AssertionError('constructor accepted a deficient extra-leaf budget')
        oversupplied = bound.normal_extra_leaves + 2
        dag = Dag(construct(widths, 'binary-normal', oversupplied))
        assert len([u for u, children in dag.graph.items() if not children]) == 1 + sum(widths) + oversupplied
        assert dag.tree_child() and dag.shortcut_free() and dag.binary()
        assert len(merge_certificates(dag, widths)) == sum(w > 1 for w in widths)
    print(f'PASS: {len(profiles)} profiles, {4 * len(profiles)} network/certificate builds')


def canonical(graph):
    """Leaf-label-preserving bottom-up code for tree-child networks."""
    assigned = {v: v for v in graph if not graph[v]}
    remaining = set(graph) - set(assigned)
    code = []
    while remaining:
        ready = sorted((tuple(sorted(assigned[c] for c in graph[v])), v)
                       for v in remaining if all(c in assigned for c in graph[v]))
        assert ready
        assert len({row for row, _ in ready}) == len(ready)
        for row, v in ready:
            code.append(row)
            assigned[v] = len(assigned)
            remaining.remove(v)
    return tuple(code)


@lru_cache(None)
def normal_graphs(n):
    if n == 2:
        return [{-1: [0, 1], 0: [], 1: []}]
    result = {}
    for b in range(n):
        def rename(v):
            return v + 1 if v >= b else v
        for network in normal_graphs(n - 1):
            old = {rename(u): [rename(v) for v in children] for u, children in network.items()}
            donors = [(u, v) for u, children in old.items() for v in children]
            for a in set(range(n)) - {b}:
                p, = (u for u, children in old.items() if a in children)
                k = min(old) - 1
                for donor in [None, *donors]:
                    if donor == (p, a):
                        continue
                    graph = {v: children.copy() for v, children in old.items()}
                    graph[b] = []
                    graph[p].remove(a)
                    graph[p].append(k)
                    if donor is None:
                        graph[k] = [a, b]
                    else:
                        u, v = donor
                        graph[u].remove(v)
                        graph[u].append(k - 1)
                        graph[k] = [a, k - 2]
                        graph[k - 1] = [v, k - 2]
                        graph[k - 2] = [b]
                    dag = Dag(graph)
                    if dag.binary() and dag.tree_child() and dag.shortcut_free():
                        result[canonical(graph)] = graph
    return list(result.values())


def verify_small_obstruction():
    graphs = normal_graphs(4)
    assert len(graphs) == 117
    for graph in graphs:
        dag = Dag(graph)
        try:
            dag.layered_lcas((3,))
        except ValueError:
            continue
        raise AssertionError('width three realized without its guard leaf')
    graph = Dag(construct((3,), 'binary', 0))
    assert graph.binary() and graph.excess() == 2
    assert graph.layered_lcas((3,))
    assert not graph.tree_child()
    print('PASS: all 117 four-leaf normal networks avoid the width-three native input')


if __name__ == '__main__':
    verify_layouts()
    verify_small_obstruction()
