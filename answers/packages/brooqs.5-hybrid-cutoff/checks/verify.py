"""Check all root placements with explicit parental trees and synthetic loci."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, inf
from random import Random
from cutoff import all_pairs, binomial_lower_tail, decode, decode_with_root, fit, pair


def parental_trees(cycle, hybrid, root_slot, variant):
    """Root at a labeled attachment node or on a nonhybrid cycle edge."""
    labels = list(cycle)
    n = len(labels)
    source, top = n, n + 1
    if isinstance(root_slot, tuple):
        i = labels.index(root_slot[0])
        assert labels[(i + 1) % n] == root_slot[1]
        labels.insert(i + 1, source)
        root_label = None
    else:
        source = root_slot
        root_label = source

    def route(step):
        i = labels.index(source)
        nodes = [source]
        while nodes[-1] != hybrid:
            i = (i + step) % len(labels)
            nodes.append(labels[i])
        return nodes

    paths = [route(1), route(-1)]
    ages = {source: 3 * n + 10, hybrid: 1}
    parents = {}
    common_edges = []
    for side, path in enumerate(paths):
        for k, v in enumerate(path[1:-1], 1):
            ages[v] = ages[source] - k * (1 + ((variant + side) % 3)) - side
        common_edges.extend(zip(path[:-2], path[1:-1]))
    for u, v in common_edges:
        parents[v] = u
    if root_label is not None:
        parents[source] = top
        ages[top] = ages[source] + 2
    for l in cycle:
        leaf = n + 2 + l
        ages[leaf] = 0
        parents[leaf] = top if l == root_label else l
    trees = []
    for path in paths:
        with_parent = parents | {hybrid: path[-2]}
        assert all(ages[parent] > ages[child] for child, parent in with_parent.items())
        trees.append(with_parent)
    return ages, trees


def lowest_ancestor_ages(cycle, ages, parents):
    n = len(cycle)

    def ancestors(leaf):
        node = n + 2 + leaf
        chain = {node}
        while node in parents:
            node = parents[node]
            chain.add(node)
        return chain

    chains = {l: ancestors(l) for l in cycle}
    return {pair(i, j): min(ages[v] for v in chains[i] & chains[j])
            for i, j in combinations(cycle, 2)}


def cutoff_model(cycle, hybrid, root_slot, variant):
    ages, trees = parental_trees(cycle, hybrid, root_slot, variant)
    matrices = [lowest_ancestor_ages(cycle, ages, parents) for parents in trees]
    truth = {key: min(M[key] for M in matrices) for key in all_pairs(cycle)}
    return ages, trees, truth


def simulate_tree(cycle, ages, parents, rng, rate):
    """An explicit Kingman genealogy in the selected parental population tree."""
    children = {node: [] for node in ages}
    for node, parent in parents.items():
        children[parent].append(node)
    root, = set(ages) - parents.keys()
    merges = {}

    def visit(node):
        if not children[node]:
            return [{node - (len(cycle) + 2)}]
        lineages = [lineage for child in children[node] for lineage in visit(child)]
        end = ages[parents[node]] if node in parents else inf
        t = ages[node]
        while len(lineages) > 1:
            t += rng.expovariate(rate * comb(len(lineages), 2))
            if t >= end:
                break
            i, j = sorted(rng.sample(range(len(lineages)), 2), reverse=True)
            first, second = lineages.pop(i), lineages.pop(j)
            for item in product(first, second):
                merges[pair(*item)] = t
            lineages.append(first | second)
        return lineages

    assert len(visit(root)) == 1
    return merges


def verify():
    rng = Random(764137)
    checked = 0
    patterns = set()
    for n in range(4, 14):
        for rep in range(3):
            cycle = list(range(n))
            rng.shuffle(cycle)
            for hybrid in cycle:
                slots = [label for label in cycle if label != hybrid]
                slots += [(cycle[i], cycle[(i+1) % n]) for i in range(n)
                          if hybrid not in (cycle[i], cycle[(i+1) % n])]
                for placement in slots:
                    _, _, true = cutoff_model(cycle, hybrid, placement, rep)
                    root_side = None if isinstance(placement, tuple) else placement
                    assert decode_with_root(cycle, true, 0) == (hybrid, root_side)
                    if isinstance(placement, tuple):
                        patterns.add("edge")
                    elif hybrid in (cycle[(cycle.index(placement)+1) % n],
                                    cycle[(cycle.index(placement)-1) % n]):
                        patterns.add("attachment-neighbor")
                    else:
                        patterns.add("attachment-other")
                    for eps in (Q(1, 11), Q(1, 5)):
                        estimates = {key: value + eps * Q(rng.randint(-2, 2), 2)
                                     for key, value in true.items()}
                        assert decode(cycle, estimates, 2 * eps) == hybrid
                    checked += 1
    assert len(patterns) == 3

    for n, hybrid, placement in ((4,0,(1,2)), (4,0,1), (4,0,2), (9,0,4)):
        cycle = list(range(n))
        ages, trees, truth = cutoff_model(cycle, hybrid, placement, 0)
        observations = [simulate_tree(cycle, ages, trees[rng.random() > 0.35], rng, 0.8)
                        for _ in range(600)]
        for row in observations:
            assert all(row[key] >= age for key, age in truth.items())
        # Replace entire loci with artificial very low values.
        for i in range(4):
            observations[i] = dict.fromkeys(truth, 0)
        label, estimates = fit(cycle, observations, max_bad=4, tolerance=Q(1, 3))
        assert label == hybrid
        assert all(0 <= estimates[key] - age <= 1/3 for key, age in truth.items())

    cycle = list(range(4))
    ages, trees, truth = cutoff_model(cycle, 0, 1, 1)
    r = 0.5
    rate_scaled = []
    for _ in range(900):
        genealogical = simulate_tree(cycle, ages, trees[rng.random() > 0.45], rng, 0.9)
        multiplier = r + 0.003 * rng.random()
        rate_scaled.append({key: multiplier * value + rng.uniform(-0.002, 0.002)
                            for key, value in genealogical.items()})
    for i in range(6):
        rate_scaled[i] = dict.fromkeys(truth, 0)
    label, estimates = fit(cycle, rate_scaled, max_bad=6, tolerance=0.2)
    assert label == 0
    assert all(-0.002 <= estimates[key] - r*age <= 0.198 for key, age in truth.items())

    # The common scale changes each inverse moment, but cancels in their ratios.
    distribution = [(Q(1, 3), Q(3, 7)), (Q(5), Q(4, 7))]
    first = [(Q(2), Q(2, 5)), (Q(9), Q(3, 5))]
    second = [(Q(3), Q(1, 2)), (Q(11), Q(1, 2))]
    for k in (1, 2, 5, 31, 100):
        latent = [sum(w * t**(-k) for t, w in series) for series in (first,second)]
        observed = [sum(w * u * (t * r)**(-k) for t, w in series for r, u in distribution)
                    for series in (first,second)]
        assert observed[0] * latent[1] == observed[1] * latent[0]

    for n in range(2, 11):
        for bad in range((n-1)//2 + 1):
            likelihood = Q(2, 7)
            actual = sum(likelihood**sum(bits) * (1-likelihood)**(n-sum(bits))
                         for bits in product((0,1), repeat=n) if sum(bits) <= 2 * bad)
            assert binomial_lower_tail(n, bad, likelihood) == actual
    print(f"Verified {checked} exact cases with three root patterns and two error budgets each.")
    print("Verified five parental coalescent fixtures, including locus rates and contamination.\nExact binomial tails and inverse moment ratios agree.")


if __name__ == "__main__":
    verify()
