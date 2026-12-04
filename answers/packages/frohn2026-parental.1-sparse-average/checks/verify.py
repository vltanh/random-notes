"""Exact finite random-insertion laws and independent native-IP/LP checks."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from types import SimpleNamespace
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from binary_depth_one import (
    DiGraph, accepted_insertions, half_integral_objectives, original_clade_counts,
    yule_histories,
)
from native_models import pps


def tree_shape(tree, vertex):
    children = tree.children[vertex]
    if not children:
        return ()
    return tuple(sorted(tree_shape(tree, x) for x in children))


def from_shape(shape):
    arcs = []

    def insert(node, vertex):
        for child in node:
            v = len(arcs) + 1
            arcs.append((vertex, v))
            insert(child, v)

    insert(shape, 0)
    return DiGraph.from_arcs(arcs)


def raw_birth_death_shapes(n):
    """Ideal Ngesh 1.2.1 topology, retaining every extinct leaf."""
    weights = Counter()

    def visit(arcs, living, total, probability):
        if total == n:
            if len(living) > 2:
                graph = DiGraph.from_arcs(arcs)
                weights[tree_shape(graph, graph.root)] += probability
            return
        if not living or total - len(living) >= n - 2:
            return
        for v in living:
            rest = living - {v}
            x = len(arcs) + 1
            visit(arcs + ((v, x), (v, x+1)), rest | {x, x+1}, total+1,
                  probability * F(2, 3*len(living)))
            visit(arcs, rest, total, probability * F(1, 3*len(living)))

    visit((), {0}, 1, F(1))
    normalizer = sum(weights.values())
    assert normalizer > 0
    return {shape: mass/normalizer for shape, mass in weights.items()}


def exact_law(n, weights):
    distribution = Counter()
    native_checks = 0
    for shape, count in weights.items():
        tree = from_shape(shape)
        transitions = list(accepted_insertions(tree))
        assert transitions
        probability = count / (len(transitions) * 2**n)
        for j, (_, net) in enumerate(transitions):
            for k, labels in enumerate(product((0, 1), repeat=n)):
                char = dict(zip(net.leaves, labels, strict=True))
                fitch, ip, lp = half_integral_objectives(net, char)
                assert fitch <= lp <= ip <= fitch + 2
                distribution[(ip, lp)] += probability
                if (j + k) % 31 == 0:
                    graph = SimpleNamespace(
                        edges=net.arcs(),
                        labels=[char.get(v) for v in range(len(net.parents))],
                        root=net.root,
                    )
                    native = pps(graph)
                    assert abs(native.solve(False)-lp/2) < 1e-8
                    assert abs(native.solve(True)-ip/2) < 1e-8
                    native_checks += 1
    assert sum(distribution.values()) == 1
    average = sum(mass * F(ip-lp, ip) for (ip, lp), mass in distribution.items() if ip)
    fraction_positive = sum(mass for (ip, lp), mass in distribution.items() if ip != lp)
    return native_checks, average, fraction_positive


def sharp_example():
    graph = DiGraph.from_arcs(((0,1),(0,2),(1,3),(2,3),(1,4),(2,5),(3,6),
                              (4,7),(4,8),(5,9),(5,10),(6,11),(6,12)))
    char = {leaf: i % 2 for i, leaf in enumerate(sorted(graph.leaves))}
    assert half_integral_objectives(graph, char) == (4, 6, 4)
    native = pps(SimpleNamespace(edges=graph.arcs(), labels=[char.get(i) for i in range(13)],
                                 root=graph.root))
    assert abs(native.solve(False)-2) < 1e-8
    assert abs(native.solve(True)-3) < 1e-8


def main():
    for n in range(2, 8):
        totals = Counter()
        trees = yule_histories(n)
        for tree in trees:
            totals.update(original_clade_counts(tree))
        for k in range(1, n):
            assert F(totals[k], len(trees)) == F(2*n, k*(k+1))
    count = 0
    for model in ("Yule", "Ngesh"):
        for n in range(2 if model == "Yule" else 3, 6):
            if model == "Yule":
                histories = yule_histories(n)
                shapes = Counter(tree_shape(t, t.root) for t in histories)
                weights = {shape: F(num, len(histories)) for shape, num in shapes.items()}
            else:
                weights = raw_birth_death_shapes(n)
            native, mean, positive = exact_law(n, weights)
            print(f"{model} n={n}: E[relative LP deficit]={mean}, "
                  f"Pr[positive deficit]={positive}")
            count += native
    sharp_example()
    print(f"Verified exact one-insertion laws and {count + 1} direct native IP/LP checks.")


if __name__ == "__main__":
    main()
