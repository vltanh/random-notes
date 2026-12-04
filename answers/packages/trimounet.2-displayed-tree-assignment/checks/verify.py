"""Exhaustive switching and finite-test checks on synthetic inputs."""

from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from assignment import compile_profiles, optimize, switch_support, switching


def network(layout):
    """A nested bridge-and-gall construction with disjoint galls."""
    parents = {}
    labels = {}

    def vertex(options):
        v = len(parents)
        parents[v] = tuple(options)
        return v

    def graft(item, p=None):
        root = vertex((p,) if p is not None else ())
        if isinstance(item, str):
            labels[item] = root
            return
        if len(item) == 2:
            for child in item:
                graft(child, root)
            return
        left, right, below = item
        left_end = root
        right_end = root
        for child in left:
            left_end = vertex((left_end,))
            graft(child, left_end)
        for child in right:
            right_end = vertex((right_end,))
            graft(child, right_end)
        retic = vertex((left_end, right_end))
        graft(below, retic)

    graft(layout)
    return parents, labels


def make_layout(rng, labels):
    pool = list(labels)
    while len(pool) > 1:
        if len(pool) > 2 and rng.randrange(4):
            parts = rng.randint(3, min(5, len(pool)))
            children = [pool.pop(rng.randrange(len(pool))) for _ in range(parts)]
            border = rng.randrange(parts)
            pool.append((children[:border], children[border:-1], children[-1]))
        else:
            pool.append(tuple(pool.pop(rng.randrange(len(pool))) for _ in range(2)))
    return pool[0]


def direct_signatures(parent, labels, queries):
    ancestors = {}
    for name, v in labels.items():
        chain = [v]
        while parent[chain[-1]] is not None:
            chain.append(parent[chain[-1]])
        ancestors[name] = chain

    def distance(a, b):
        path_a, path_b = ancestors[a], ancestors[b]
        shared = len(set(path_a) & set(path_b))
        return len(path_a) + len(path_b) - 2 * shared

    values = {}
    for q in queries:
        if len(q) == 3:
            pair_ancestors = [len(set(ancestors[a]) & set(ancestors[b]))
                              for a, b in combinations(q, 2)]
            best = max(pair_ancestors)
            values[q] = pair_ancestors.index(best) if pair_ancestors.count(best) == 1 else None
        else:
            a, b, c, d = q
            sums = [distance(a, b) + distance(c, d), distance(a, c) + distance(b, d),
                    distance(a, d) + distance(b, c)]
            best = min(sums)
            values[q] = sums.index(best) if sums.count(best) == 1 else None
    return values


def exhaustive():
    rng = Random(18500)
    comparisons = 0
    marker_count = 0
    switching_count = 0
    layouts = [make_layout(rng, [str(j) for j in range(rng.randint(4, 12))]) for _ in range(220)]
    layouts += [((['a'], ['b'], 'c'), ([], ['d'], ('e', 'f')))]
    for layout in layouts:
        parents, labels = network(layout)
        query = [q for width in (3, 4) for q in combinations(sorted(labels), width)]
        profiles = compile_profiles(parents, labels, query)
        retics = [v for v, options in parents.items() if len(options) == 2]
        cost = {q: {s: rng.randint(-5, 5) for s in (None, 0, 1, 2)}
                for q in query if rng.random() < 0.8}
        reported = optimize(profiles, cost, retics)
        totals = {}
        for choice in product((0, 1), repeat=len(retics)):
            picked = dict(zip(retics, choice))
            displayed = direct_signatures(switching(parents, picked), labels, query)
            for q, signature in displayed.items():
                profile = profiles[q]
                implied = profile.second if picked.get(profile.blob_choice, 0) else profile.first
                assert signature == implied, (q, signature, implied, layout, choice)
            totals[choice] = sum(cost[q][displayed[q]] for q in cost)
            comparisons += len(query)
        minima = {key for key, value in totals.items() if value == min(totals.values())}
        choices = set(product(*(reported.choices[v] for v in retics)))
        assert reported.score == min(totals.values())
        assert choices == minima
        for i, v in enumerate(retics):
            for b in (0, 1):
                best_forced = min(loss for key, loss in totals.items() if key[i] == b)
                assert reported.forced_extra_cost[v][b] == best_forced - reported.score
        marker_count += len(query)
        switching_count += len(totals)
    return len(layouts), marker_count, switching_count, comparisons


def invisible():
    parents, labels = network((([], ['a'], ('b', 'c')), ('d', 'e')))
    markers = [q for width in (3, 4) for q in combinations(sorted(labels), width)]
    assert all(p.blob_choice is None for p in compile_profiles(parents, labels, markers).values())


def multinomial(n, i, j, k):
    assert i + j + k == n
    return factorial(n) // (factorial(i) * factorial(j) * factorial(k))


def held_out_evidence():
    # Two simple nulls, each with one of the guiding types absent, and
    # both labelled alternatives possible on the positive-gain example.
    scenarios = [(F(1, 5), F(3, 5), F(1, 5)),
                 (F(4, 5), F(1, 10), F(1, 10)),
                 (F(2, 5), F(2, 5), F(1, 5))]
    levels = (F(1, 20), F(1, 10), F(1, 4))
    n = 20
    powers = []
    for p in scenarios:
        probs = []
        for alpha in levels:
            prob = F(0)
            for i in range(n + 1):
                for j in range(n - i + 1):
                    k = n - i - j
                    if switch_support(i, j, k) <= alpha:
                        prob += multinomial(n, i, j, k) * p[0] ** i * p[1] ** j * p[2] ** k
            probs.append(prob)
        powers.append(probs)
    assert all(x <= a for null in powers[:2] for x, a in zip(null, levels))
    assert switch_support(0, 0, 0) == 1
    assert switch_support(20, 20, 0) == 1 / 2 ** 20
    return [tuple(round(float(p), 5) for p in row) for row in powers]


if __name__ == "__main__":
    cases, markers, switches, cells = exhaustive()
    invisible()
    print(f"{cases} level-1 networks, {markers} markers, {switches} switchings, {cells} exact comparisons")
    print("Every minimum switching and per-state forcing cost agrees with exhaustive search")
    print(f"Exact test sizes and example power at three levels: {held_out_evidence()}")
