"""Dense CTMC, all flag assignments, and independent calibrations."""

from itertools import product

import numpy as np
from scipy.linalg import expm, norm

from covarion import (
    Pulse, RootedLikelihood, Segment, SharedPulse,
    membership_pulse, reset_for_arrival, segment_marginal_and_counts, stationary_general,
)


def equal_symbols(n):
    base = np.full(n, 1 / n)
    return np.tile(base, (n, 1)) - np.eye(n), base


def random_symbols(n, rng):
    base = rng.uniform(0.1, 1, n)
    base /= base.sum()
    exchange = rng.uniform(0.05, 1, (n, n))
    exchange = (exchange + exchange.T) / 2
    matrix = exchange * base[None, :]
    matrix -= np.diag(matrix.sum(axis=1))
    return matrix, base


def dense_edge(symbols, pieces, flags, hidden):
    alphabet = len(symbols)
    operator = np.eye(hidden * alphabet)
    for piece in pieces:
        if isinstance(piece, Segment):
            full = np.kron(piece.switching, np.eye(alphabet))
            full += np.kron(np.diag(piece.multipliers), symbols)
            operator = operator @ expm(piece.time * full)
        else:
            kernel = piece.kernel if isinstance(piece, Pulse) else (piece.yes if flags[piece.flag] else piece.no)
            operator = operator @ np.kron(kernel, np.eye(alphabet))
    return operator


def direct_likelihood(tree, root, R, p, h, observed, groups):
    root_p = np.kron(h, p)
    total = 0
    for values in product((0, 1), repeat=len(groups)):
        flags = dict(zip(groups, values))
        weight = np.prod([groups[name] if value else 1-groups[name] for name, value in flags.items()])

        def visit(node):
            likelihood = np.ones(root_p.shape)
            if node in observed:
                likelihood *= np.tile(np.arange(len(p)) == observed[node], len(h))
            for child, pieces in tree.get(node, {}).items():
                likelihood *= dense_edge(R, pieces, flags, len(h)) @ visit(child)
            return likelihood

        total += weight * (root_p @ visit(root))
    return total


def tree_calibrations():
    rng = np.random.default_rng(225)
    amount = 0
    for alphabet, hidden in ((2, 3), (4, 3), (5, 3), (20, 6)):
        M, base = random_symbols(alphabet, rng)
        h = rng.dirichlet(np.ones(hidden))
        rates = np.linspace(0, 2, hidden)
        segment = Segment(0.18, reset_for_arrival(h, rng.dirichlet(4*np.ones(hidden)), 0.18, 40), rates)
        other = Segment(0.21, reset_for_arrival(h, rng.dirichlet(4*np.ones(hidden)), 0.21, 32), rates[::-1])
        reset = membership_pulse(hidden, [False] + [True] * (hidden-1),
                                 [0, 1] + [0] * (hidden-2), 0.35, 0.12, 0)
        no = np.eye(hidden)
        group_a = SharedPulse("site-set A", no, reset)
        group_b = SharedPulse("site-set B", no, reset)
        independent = Pulse(reset)
        trees = [
            ({0: {1: [segment], 2: [group_a, other]}, 1: {3: [group_a, segment], 4: [other]}},
             {"site-set A": 0.42}),
            ({0: {1: [segment], 2: [other]}, 1: {3: [group_a, segment], 4: [group_a, other]},
              2: {5: [group_b, segment], 6: [group_b, other]}},
             {"site-set A": 0.42, "site-set B": 0.7}),
            ({0: {1: [segment, independent], 2: [group_a, other]},
              1: {3: [group_a, segment], 4: [group_b, other]},
              3: {5: [group_b, other, group_a, segment]}},
             {"site-set A": 0.2, "site-set B": 0.8}),
        ]
        for tree, groups in trees:
            model = RootedLikelihood(tree, 0, base, M, h, groups)
            leaves = set(y for children in tree.values() for y in children) - set(tree)
            assert np.isclose(model.site({}), 1, rtol=1e-12, atol=1e-12)
            for _ in range(8):
                pattern = {leaf: rng.integers(0, alphabet) for leaf in leaves}
                expected = direct_likelihood(tree, 0, M, base, h, pattern, groups)
                observed = model.site(pattern)
                assert np.isclose(expected, observed, rtol=2e-11, atol=5e-14)
                amount += 1
    return amount


def stationary_calibrations():
    rng = np.random.default_rng(2007)
    amount = 0
    for gamma in (np.array([1.]), np.array([0.3, 0.8, 1.9]), np.array([0.1, 0.3, 1.2, 2.4])):
        for off_to_on, on_to_off, on_switch, w in (
                (0.45, 0.3, 0.21, 0.7), (0.8, 0, 0.4, 0.9), (0.1, 0.6, 0, 1)):
            generator, multipliers, hidden = stationary_general(gamma, off_to_on, on_to_off, on_switch, w)
            assert norm(hidden @ generator) < 1e-14
            assert np.isclose(hidden @ multipliers, 1)
            R, p = random_symbols(5, rng)
            piece = Segment(0.4, generator, multipliers)
            model = RootedLikelihood({0: {1: [piece], 2: [piece]}}, 0, p, R, hidden)
            g = len(gamma)
            covarion_p = hidden[:2*g] / w
            emm = Segment(0.4, generator[:2*g, :2*g], multipliers[:2*g])
            covarion = dense_edge(R, [emm], {}, 2*g)
            ras_matrices = [expm(0.4 * rate * R) for rate in gamma]
            for x, y in product(range(5), repeat=2):
                a = covarion @ np.tile(np.arange(5) == x, 2*g)
                b = covarion @ np.tile(np.arange(5) == y, 2*g)
                covarion_mass = np.kron(covarion_p, p) @ (a*b)
                ras_mass = np.mean([p @ (m[:, x] * m[:, y]) for m in ras_matrices])
                expected = w * covarion_mass + (1-w) * ras_mass
                assert np.isclose(expected, model.site({1: x, 2: y}), atol=2e-13)
                amount += 1
    return amount


def marginal_calibrations():
    rng = np.random.default_rng(2008)
    amount = 0
    for hidden in (2, 3, 5):
        for _ in range(30):
            h0 = rng.dirichlet(np.ones(hidden))
            h1 = rng.dirichlet(np.ones(hidden))
            time = rng.uniform(0.05, 1.1)
            minimum = max(0, -np.log(min(h1 / h0))) / time
            intensity = minimum + 1
            switch = reset_for_arrival(h0, h1, time, intensity)
            d = rng.uniform(0.05, 1.5, hidden)
            piece = Segment(time, switch, d)
            new, counts = segment_marginal_and_counts(piece, h0)
            assert np.allclose(new, h1, rtol=2e-12)
            equilibrium = (h1 - np.exp(-time*intensity)*h0) / (-np.expm1(-time*intensity))
            analytic = time * (equilibrium @ d) + (-np.expm1(-time*intensity) / intensity
                                                    * ((h0-equilibrium) @ d))
            assert np.isclose(counts, analytic, rtol=1e-12)
            assert np.isclose(segment_marginal_and_counts(Segment(time, switch, d/counts), h0)[1], 1)
            amount += 1
    return amount


def shared_flags_replay():
    R, base = equal_symbols(4)
    root = np.array([0.8, 0.2])
    zero, run = np.eye(2), np.array([[0, 1.], [0, 1.]])
    rate_change = Segment(0.5, np.zeros((2, 2)), np.array([0, 1.]))
    pulse = SharedPulse("paired", zero, run)
    shared = RootedLikelihood({0: {1: [pulse, rate_change], 2: [pulse, rate_change]}}, 0, base, R,
                              root, {"paired": 0.2})
    private = Pulse(0.8*zero + 0.2*run)
    independent = RootedLikelihood({0: {1: [private, rate_change], 2: [private, rate_change]}}, 0, base, R,
                                   root)
    assert abs(shared.site({1: 0, 2: 0}) - independent.site({1: 0, 2: 0})) > 0.001
    eligibility = membership_pulse(2, [False, True], [0, 1], 0.2, 0, 0)
    assert np.allclose(root @ eligibility, [0.64, 0.36])
    tree = {0: {i: [rate_change] for i in range(1, 1601)}}
    tree_model = RootedLikelihood(tree, 0, base, R, np.array([0, 1.]))
    observed = {i: (i % 4) for i in tree[0]}
    assert np.isfinite(tree_model.site_log_probability(observed))
    assert tree_model.site_log_probability(observed) < -750


if __name__ == "__main__":
    print(f"Dense, correlated, and independent likelihood comparisons: {tree_calibrations()}")
    print(f"Stationary PROCOV-specialization comparisons: {stationary_calibrations()}")
    print(f"Marginal, occupation, and count-scale comparisons: {marginal_calibrations()}")
    shared_flags_replay()
    print("Shared-site pulse distinction and 1,600-tip log-scale fixture passed")
