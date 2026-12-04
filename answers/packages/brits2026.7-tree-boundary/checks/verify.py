"""Independent exact local Fourier and synthetic ordinary-state checks."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from boundary_trees import (  # noqa: E402
    Cycle, IDENTITY, TreeObstruction, allowed, connector_squares,
    edge, positive_case, reduce_boundaries, split_spectra, squares, stoch_inequality,
)


def spectrum(a, b=None, c=None):
    return (Q(1), Q(a), Q(a if b is None else b), Q(a if c is None else c))


def local_formula_matches(f, A, B):
    L, R, Z = connector_squares(f, A, B)
    return all(
        (A[t] * f[h] + B[t] * f[g])**2 == L[g] * R[h] * Z[t]
        for g, h in product(range(4), repeat=2)
        for t in (g ^ h,)
    )


def scale(weight, channel):
    return tuple(weight * a for a in channel)


def local_checks():
    grid = tuple(map(Q, ('1/8', '1/4', '1/2', '3/4', '1')))
    admissible = [(Q(1), *coeff) for coeff in product(grid, repeat=3)
                  if allowed(squares((Q(1), *coeff)), 'K3P')]
    rand = Random(74)
    count = 0
    for f in admissible:
        for d, e in zip(rand.choices(admissible, k=18), rand.choices(admissible, k=18)):
            A, B = scale(Q(2, 5), d), scale(Q(3, 5), e)
            assert positive_case(f, A, B) == local_formula_matches(f, A, B)
            count += 1
        A, B = scale(Q(1, 5), spectrum(Q(1, 2))), scale(Q(4, 5), spectrum(Q(1, 2)))
        assert positive_case(f, A, B) == local_formula_matches(f, A, B)
        count += 1
    assert local_formula_matches(spectrum('1/4', '1', '1/4'), A, B)
    for a, b, c in product(grid, repeat=3):
        assert stoch_inequality(a*a, b*b, c*c) == (a+b <= 1+c)
    return count


def inverse_fourier(channel):
    return tuple(sum((1 if (g & x).bit_count() % 2 == 0 else -1) * channel[g]
                     for g in range(4)) / 4 for x in range(4))


def raw_spectrum(channel):
    result = tuple(Q(isqrt(a.numerator), isqrt(a.denominator)) for a in channel)
    assert squares(result) == channel
    return result


def tree_distribution(edges, leaves):
    """Generate exact probabilities by ordinary-state pruning."""
    root = next(a for pair in edges for a in pair if a not in leaves)
    adjacency = {}
    kernels = {pair: inverse_fourier(value) for pair, value in edges.items()}
    for a, b in edges:
        adjacency.setdefault(a, []).append(b)
        adjacency.setdefault(b, []).append(a)
    visit = [(root, None)]
    for v, parent in visit:
        visit.extend((w, v) for w in adjacency[v] if w != parent)
    assert len(visit) == len(adjacency)
    for pattern in product(range(4), repeat=len(leaves)):
        labels = dict(zip(sorted(leaves), pattern))
        factors = {}
        for v, parent in reversed(visit):
            if v in labels:
                state_likelihood = [Q(int(x == labels[v])) for x in range(4)]
            else:
                state_likelihood = [Q(1)] * 4
            for msg in factors.get(v, ()):
                state_likelihood = [a * b for a, b in zip(state_likelihood, msg)]
            if parent is None:
                yield sum(state_likelihood) / 4
            else:
                p = kernels[edge(v, parent)]
                msg = [sum(p[x ^ y] * state_likelihood[y] for y in range(4)) for x in range(4)]
                factors.setdefault(parent, []).append(msg)


def sunlet(backbone, pendant=None):
    n = len(backbone) + 2
    cycle = Cycle(tuple(range(n, 2*n - 1)), 2*n - 1, Q(1, 2))
    half = spectrum(Q(1, 2))
    u, v, z = cycle.backbone[0], cycle.backbone[-1], cycle.hybrid
    edges = {edge(a, b): channel
             for a, b, channel in zip(cycle.backbone, cycle.backbone[1:], backbone)}
    edges.update({edge(u, z): half, edge(v, z): half})
    edges.update({edge(i, i+n): half for i in range(n)})
    if pendant is not None:
        edges[edge(n-1, z)] = pendant
    return edges, cycle, frozenset(range(n))


def two_switches(edges, cycle):
    for u in (cycle.backbone[0], cycle.backbone[-1]):
        cut = edge(u, cycle.hybrid)
        yield {pair: channel for pair, channel in edges.items() if pair != cut}


def compare_pattern_tables(edges, cycle, leaves, reduced):
    switches = list(two_switches(edges, cycle))
    original = [tree_distribution(tree, leaves) for tree in switches]
    recovered = tree_distribution({pair: raw_spectrum(c) for pair, c in reduced.items()}, leaves)
    count = 0
    mass = Q(0)
    for p, q, r in zip(*original, recovered, strict=True):
        assert p >= 0 and q >= 0 and r == (p+q)/2
        count += 1
        mass += r
    assert mass == 1
    return count


def reject(edges, cycles, leaves, model, message):
    try:
        reduce_boundaries(edges, cycles, leaves, model)
    except TreeObstruction as error:
        assert message in str(error)
    else:
        raise AssertionError("expected a tree obstruction")


def graph_checks():
    subgroup = spectrum('1/4', '1', '1/4')
    edges, cycle, leaves = sunlet((IDENTITY, subgroup, IDENTITY))
    tree = reduce_boundaries(edges, (cycle,), leaves, 'K2P', embeddable=True)
    witness = {frozenset({2, 3, 4}), frozenset({2, 3})}
    splits = split_spectra(tree, leaves)
    assert witness <= splits.keys()
    assert splits[frozenset({4})] == squares(spectrum('5/16', '1/4', '5/16'))
    count = compare_pattern_tables(edges, cycle, leaves, tree)
    for displayed in two_switches(edges, cycle):
        clamped = {pair: squares(channel) for pair, channel in displayed.items()}
        assert len(witness & split_spectra(clamped, leaves).keys()) == 1
    edges, cycle, leaves = sunlet((subgroup,))
    tree = reduce_boundaries(edges, (cycle,), leaves, 'K3P')
    assert all(channel != IDENTITY for channel in edges.values())
    count += compare_pattern_tables(edges, cycle, leaves, tree)
    edges, cycle, leaves = sunlet((spectrum('1/16', '1', '1/16'),), spectrum('3/4'))
    reject(edges, (cycle,), leaves, 'K2P', "effective transition")

    edges, cycle, leaves = sunlet((subgroup, subgroup))
    reject(edges, (cycle,), leaves, 'K2P', "multiple nonidentity")
    for a, b in product((Q(1, 4), Q(1, 2), Q(3, 4)), repeat=2):
        A, B = Q(1, 5), Q(2, 7)
        q4 = A*b+B*a
        assert q4 - a*(A*a*b+B) == A*b*(1-a*a) > 0
        assert q4 - b*(A+B*a*b) == B*a*(1-b*b) > 0
        assert q4 - a*b*(A*a+B*b) == A*b*(1-a*a)+B*a*(1-b*b) > 0

    edges, cycle, leaves = sunlet((IDENTITY, IDENTITY))
    tree = reduce_boundaries(edges, (cycle,), leaves, 'JC')
    assert len(tree) == len(leaves)
    count += compare_pattern_tables(edges, cycle, leaves, tree)

    edges, cycle, leaves = sunlet((spectrum('1/2'), spectrum('1/2')))
    reject(edges, (cycle,), leaves, 'JC', "multiple nonidentity")
    for d in (Q(0), Q(1)):
        tree = reduce_boundaries(edges, (Cycle(cycle.backbone, cycle.hybrid, d),), leaves, 'JC')
        switch = list(two_switches(edges, cycle))[int(d)]
        count += len(list(zip(tree_distribution(switch, leaves),
                              tree_distribution({e: raw_spectrum(c) for e,c in tree.items()}, leaves),
                              strict=True)))
        assert list(tree_distribution(switch, leaves)) == list(
            tree_distribution({e: raw_spectrum(c) for e,c in tree.items()}, leaves))
    # A bad intermediate connector can become stochastic after composing
    # across a bridge shared by two cycles.
    half = spectrum('1/2')
    first = Cycle((4, 5), 6, Q(1, 2))
    second = Cycle((7, 8), 9, Q(1, 2))
    leaves = frozenset(range(4))
    graph = {(0, 4): half, (1, 5): half, (2, 8): half, (3, 9): half,
             (4, 5): spectrum('1/16', '1', '1/16'),
             (4, 6): half, (5, 6): half, (6, 7): spectrum('3/4'),
             (7, 8): subgroup, (7, 9): half, (8, 9): half}
    reduced = reduce_boundaries(graph, (first, second), leaves, 'K2P')
    bridge = split_spectra(reduced, leaves)[frozenset({2, 3})]
    assert bridge == squares(spectrum('51/128', '3/8', '51/128'))
    displayed = []
    for one in two_switches(graph, first):
        displayed.extend(tree_distribution(two, leaves) for two in two_switches(one, second))
    recovered = tree_distribution({pair: raw_spectrum(c) for pair, c in reduced.items()}, leaves)
    for *patterns, value in zip(*displayed, recovered, strict=True):
        assert sum(patterns) / 4 == value
        count += 1
    return count


if __name__ == '__main__':
    print(f'PASS: {local_checks()} formal star checks and 125 rational stochastic inequalities')
    print(f'PASS: {graph_checks()} ordinary-state pattern checks, three obstruction classes and nine quartets')
