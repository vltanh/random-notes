"""Independent dense likelihood, derivative checks, and a synthetic fit."""

from dataclasses import replace
from itertools import product
from time import perf_counter

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize
from scipy.special import logsumexp

from gradient import Category, Edge, MixtureLikelihood


def symbol_generator(size, rng):
    p = rng.dirichlet(np.ones(size) * 3)
    rate = rng.uniform(0.15, 1.5, (size, size))
    rate = (rate + rate.T) / 2 * p[None, :]
    rate -= np.diag(rate.sum(axis=1))
    return rate, p


def hidden_generator(size, rng):
    rates = rng.uniform(0.12, 1.2, (size, size))
    return rates - np.diag(rates.sum(axis=1))


def instance(seed, polytomy=False):
    rng = np.random.default_rng(seed)
    children = {0: (1, 2, 3), 1: (4, 5), 2: (6, 7)} if polytomy else {0: (1, 2), 1: (3, 4)}
    leaves = sorted({c for cs in children.values() for c in cs} - set(children))
    a, k = 4, 3
    R, p = symbol_generator(a, rng)
    categories = []
    for _ in range(2):
        entries = {}
        for parent, descendants in children.items():
            for child in descendants:
                entry = Edge(rng.uniform(0.1, 0.9), hidden_generator(k, rng), rng.uniform(0.17, 2.3, k))
                entries[parent, child] = entry
        categories.append(Category(rng.dirichlet(np.ones(k) * 2), entries))
    logits = rng.normal(size=len(categories))
    patterns = []
    for trial in range(7):
        observed = {leaf: rng.integers(0, a) for leaf in leaves if rng.random() > 0.12}
        if trial % 3 == 0:
            observed[0] = rng.integers(0, a)
        patterns.append((observed, int(rng.integers(1, 12))))
    return children, R, p, tuple(categories), logits, patterns


def dense_score(children, R, p, categories, logits, patterns):
    root_priors, transitions = [], []
    for category in categories:
        root_priors.append(np.kron(category.root_hidden, p))
        dynamics = {}
        for edge, entry in category.edges.items():
            full = np.kron(entry.switching, np.eye(len(p)))
            full += np.kron(np.diag(entry.multipliers), R)
            dynamics[edge] = expm(entry.time * full)
        transitions.append(dynamics)
    normalized_logits = logits - logsumexp(logits)
    total = 0
    for pattern, count in patterns:
        logs = []
        for root, matrices in zip(root_priors, transitions):
            def visit(v):
                observed = pattern.get(v)
                node = np.ones_like(root)
                if observed is not None:
                    node *= np.tile(np.arange(len(p)) == observed, len(root) // len(p))
                for child in children.get(v, ()):
                    node *= matrices[v, child] @ visit(child)
                return node

            logs.append(np.log(root @ visit(0)))
        total += count * logsumexp(normalized_logits + logs)
    return total


def perturb_category(categories, z, edge, entry):
    new = list(categories)
    new[z] = replace(categories[z], edges=categories[z].edges | {edge: entry})
    return tuple(new)


def compare():
    comparisons = 0
    for seed in (213, 642, 2009):
        inputs = instance(seed, polytomy=seed % 2 == 1)
        children, R, p, categories, logits, patterns = inputs
        start = perf_counter()
        score = MixtureLikelihood(0, children, R, p, categories, logits).scores(patterns)
        analytic_elapsed = perf_counter() - start
        exact = dense_score(*inputs)
        assert np.isclose(exact, score.likelihood, atol=1e-10)
        step = 2e-5
        finite_start = perf_counter()

        def score_at(new_categories=categories, new_logits=logits):
            return dense_score(children, R, p, new_categories, new_logits, patterns)

        def near(entry, delta):
            return (entry(delta) - entry(-delta)) / (2*delta)

        def check(expected, direct):
            nonlocal comparisons
            assert np.isclose(expected, direct, atol=4e-8, rtol=8e-6), (expected, direct)
            comparisons += 1

        for z in range(len(categories)):
            e_z = np.eye(len(categories))[z]
            check(score.logits[z], near(lambda x: score_at(new_logits=logits + x*e_z), step))
            for edge, entry in categories[z].edges.items():
                grad = score.edges[z][edge]

                def direction(deform):
                    return near(lambda x: score_at(perturb_category(categories, z, edge, deform(x))), step)

                check(grad.time, direction(lambda x: replace(entry, time=entry.time + x)))
                for row, d in enumerate(np.eye(len(entry.multipliers))):
                    check(grad.multipliers[row],
                          direction(lambda x: replace(entry, multipliers=entry.multipliers + x*d)))
                for i, j in product(range(len(entry.multipliers)), repeat=2):
                    if i == j:
                        continue
                    rule = np.zeros_like(entry.switching)
                    rule[i, j] = 1
                    rule[i, i] = -1
                    check(grad.switch_rate(i, j),
                          direction(lambda x: replace(entry, switching=entry.switching + x*rule)))
        finite_elapsed = perf_counter() - finite_start
        assert np.isclose(score.logits.sum(), 0, atol=1e-12)
        if seed == 2009:
            print(f"Polytomy fixture: joint score/gradient {analytic_elapsed:.3f}s, "
                  f"dense central-difference replay {finite_elapsed:.3f}s")
    return comparisons


def synthetic_fit():
    rng = np.random.default_rng(13)
    children = {0: (1, 2), 1: (3, 4), 2: (5, 6)}
    R, p = symbol_generator(4, rng)
    paths = [(v, u) for v, next_nodes in children.items() for u in next_nodes]
    prototype = tuple(Category(np.array([0.6, 0.4]), {
        e: Edge(0.25 + 0.09*i, np.array([[-0.8, 0.8], [0.35, -0.35]]),
                np.array([0.02, 1.6])) for i, e in enumerate(paths)
    }) for _ in range(2))
    selected_edge = paths[2]
    logits = np.log([0.38, 0.62])

    def model(params):
        def category(z):
            factor = np.exp(params[0] + z * params[1])
            fixed_scales = [1.0, 1.4, 1.0, 0.55, 2.0, 0.64]
            edges = {edge: replace(p, switching=p.switching * (factor if edge == selected_edge
                                                               else fixed_scales[i]*(1+0.7*z)))
                     for i, (edge, p) in enumerate(prototype[z].edges.items())}
            return replace(prototype[z], edges=edges)
        return tuple(category(z) for z in range(2))

    truth = np.array([-0.25, 0.58])
    actual = MixtureLikelihood(0, children, R, p, model(truth), logits)
    hist = []
    for letters in product(range(4), repeat=4):
        pat = dict(zip((3, 4, 5, 6), letters))
        obs = np.exp(actual.scores([(pat, 1)], derivatives=False).likelihood)
        hist.append((pat, obs))
    assert np.isclose(sum(weight for _, weight in hist), 1)

    def objective(params):
        categories = model(params)
        result = MixtureLikelihood(0, children, R, p, categories, logits).scores(hist)
        multiplier = [np.sum(result.edges[z][selected_edge].switching *
                             categories[z].edges[selected_edge].switching) for z in range(2)]
        return -result.likelihood, -np.array([sum(multiplier), multiplier[1]])

    trained = minimize(objective, truth + np.array([0.15, -0.11]), jac=True,
                       options={"gtol": 1e-12, "maxiter": 200})
    assert np.linalg.norm(trained.jac) < 2e-9
    assert np.allclose(trained.x, truth, atol=0.005)
    return trained.x


if __name__ == "__main__":
    print(f"Directional derivatives against independent dense replay: {compare()}")
    print("Fitted synthetic log lineage scale and category contrast:", synthetic_fit())
