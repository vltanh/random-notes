"""Synthetic checks of exact model moments, score calibration and sparse integration."""

import argparse
import random

import numpy as np
from scipy.stats import nbinom

from pair_moments import Model, Scores, categorical_emissions, preprocess, query, srnj_callback


CALIB_DIRTY = {"shape": [30, 30, 30], "probability": [30/32, 30/45, 30/58]}
CALIB_CLEAR = {"shape": [60, 60, 60], "probability": [60/62, 60/120, 60/178]}


def joint_table(model, times):
    p, a, b = [model.transition(t) for t in times]
    joint = np.einsum("s,su,sv->uv", p[model.root], a, b)
    return joint.reshape((model.width,) * 4).transpose(0, 2, 1, 3).reshape(
        model.width**2, model.width**2
    )


def decode(model, joint):
    pi = joint.sum(axis=1)
    return pi, joint / pi[:, None]


def known_cuts_matrix(cuts, law):
    cr = nbinom.cdf(np.array(cuts)[None, :],
                   np.array(law["shape"])[:, None], np.array(law["probability"])[:, None])
    return np.diff(np.column_stack((np.zeros(len(cr)), cr, np.ones(len(cr)))), axis=1)


def moment_fixtures():
    count = 0
    for α, β, γ in [(0.0, 0.5, 0.0), (0.17, 0.20, 0.30), (0.47, 0.06, 1.8)]:
        model = Model(2, α, β, γ, .75, 4.0)
        np.testing.assert_allclose(model.q @ model.f, -model.kappa * model.f, atol=1e-12)
        gap = np.sum(model.q[model.root] * (model.f - 1)**2) / model.width**2
        derivative = np.diff([np.exp(model.log_h(t)) for t in np.linspace(0, 2, 101)]) / .02
        assert np.min(derivative) >= gap
        for a_law, b_law in [(CALIB_CLEAR, CALIB_CLEAR), (CALIB_CLEAR, CALIB_DIRTY),
                             (CALIB_DIRTY, CALIB_CLEAR), (CALIB_DIRTY, CALIB_DIRTY)]:
            a_cuts, a_dual = categorical_emissions(a_law["shape"], a_law["probability"])
            b_cuts, b_dual = categorical_emissions(b_law["shape"], b_law["probability"])
            ae = known_cuts_matrix(a_cuts, a_law)
            be = known_cuts_matrix(b_cuts, b_law)
            tab_a = a_dual @ model.f_matrix @ a_dual.T
            tab_b = b_dual @ model.f_matrix @ b_dual.T
            np.testing.assert_allclose(ae @ tab_a @ ae.T, model.f_matrix, atol=1e-12)
            np.testing.assert_allclose(be @ tab_b @ be.T, model.f_matrix, atol=1e-12)
            for shared in [0., .03, .37, 1.1]:
                for left, right in [(0.8, .95), (1.4, .8), (.8, 1.4)]:
                    joint = joint_table(model, (shared, left, right))
                    pi, m = decode(model, joint)
                    np.testing.assert_allclose(pi @ m, pi, atol=1e-12)
                    rho = (abs(m[:, None, :] - m[None, :, :]).sum(axis=2) / 2).max()
                    assert rho <= model.rho + 1e-12
                    oa = ae @ tab_a @ ae.T
                    ob = be @ tab_b @ be.T
                    a = oa[:, None, :, None].reshape(model.width, 1, model.width, 1)
                    b = ob[None, :, None, :].reshape(1, model.width, 1, model.width)
                    j = joint.reshape((model.width,) * 4)
                    ua, ub, w = (float(np.sum(j * x)) for x in [a, b, a * b])
                    np.testing.assert_allclose(ua, np.exp(-model.kappa * (shared + left)), atol=1e-12)
                    np.testing.assert_allclose(ub, np.exp(-model.kappa * (shared + right)), atol=1e-12)
                    recovered = model.invert_log_h(np.log(w / (ua * ub)), 1e-10)
                    assert recovered.lo - 1e-9 <= shared <= recovered.hi + 1e-9
                    count += 1
    print(f"Checked calibrated duals and moment inversion for {count} exact-model triples.")


def simulated_pair(model, times, windows, stationary, rng, alternating=False):
    j = joint_table(model, times)
    pi, m = decode(model, j)
    cdf = m.cumsum(axis=1)
    cdf[:, -1] = 1
    path = np.empty(windows, dtype=int)
    path[0] = rng.choice(len(pi), p=pi) if stationary else model.root
    for i, draw in enumerate(rng.random(windows - 1), 1):
        path[i] = cdf[path[i - 1]].searchsorted(draw)
    res = []
    for k, states in enumerate([path // model.width, path % model.width]):
        laws = CALIB_CLEAR if k == 0 or not alternating else [
            CALIB_CLEAR if (i // 617) % 2 else CALIB_DIRTY for i in range(windows)
        ]
        if isinstance(laws, dict):
            shape, p = [np.asarray(laws[key])[states] for key in ("shape", "probability")]
        else:
            shape = np.array([law["shape"][s] for law, s in zip(laws, states)])
            p = np.array([law["probability"][s] for law, s in zip(laws, states)])
        observed = rng.negative_binomial(shape, p)
        res.append(preprocess(model, observed, laws))
    return res


def simulations():
    model = Model(2, 0.14, 0.45, 0.2, 0.95, 2.6)
    truth = (.15, 1.05, 1.20)
    expected = dict(zip(["shared", "left", "right", "distance"], [*truth, sum(truth[1:])]))
    n_checked = 0
    rng = np.random.default_rng(78139)
    for stationary in [False, True]:
        for n_windows in [4096, 16000, 64000]:
            pair = simulated_pair(model, truth, n_windows, stationary, rng, alternating=True)
            res = query(model, *pair, stationary=stationary)
            reverse = query(model, *reversed(pair), stationary=stationary)
            assert res["point"]["left"] == reverse["point"]["right"]
            assert res["point"]["right"] == reverse["point"]["left"]
            assert res["point"]["shared"] == reverse["point"]["shared"]
            assert all(res["intervals"][name][0] <= expected[name] <= res["intervals"][name][1]
                       for name in expected)
            if stationary and n_windows == 64000:
                print("Illustrative 64,000-window stationary fit:", res)
            n_checked += 1
    print(f"Verified seeded interval and orientation checks for {n_checked} synthetic HMM draws.")
    counts = [4, 40, 6, 90, 14, 3, 17, 8, 33, 8]
    chromosomes = preprocess(model, counts, CALIB_CLEAR, [3, 1, 6])
    alone = [preprocess(model, counts[:3], CALIB_CLEAR),
             preprocess(model, counts[4:], CALIB_CLEAR)]
    np.testing.assert_array_equal(chromosomes.observed, np.concatenate([s.observed for s in alone]))
    np.testing.assert_array_equal(chromosomes.ages, [0, 0, 1, 2])
    print("Verified chromosome restarts, singleton omission and no cross-boundary scores.")
    return model, pair


def native_test(model, pair):
    from sparsernj.distance_provider import LazyDistanceProvider
    from sparsernj.sparse_rnj import sparse_rnj

    rng = np.random.default_rng(54)
    cells = [*pair, *(Scores(rng.permutation(s.observed), s.lo, s.hi, s.ages) for s in pair)]
    labels = ["a", "b", "c", "d"]
    callback = srnj_callback(model)
    dp = LazyDistanceProvider(cells, labels, callback, track_distinct_calls=True)
    truth = callback(cells, 0, 1)
    assert dp.dist("a", "b") == truth[:2]
    assert dp.dist("b", "a") == truth[::2]
    assert dp.num_calls == 1
    random.seed(57)
    tree = sparse_rnj(dp, initial_taxa=labels[:3], insertion_order=labels[3:], k=1)
    assert {x for x in tree if tree.out_degree(x) == 0} == set(labels)
    print(f"Native SRNJ API replay returned four leaves and made {dp.num_calls} distinct pair queries.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    moment_fixtures()
    model, pair = simulations()
    if args.native:
        native_test(model, pair)
