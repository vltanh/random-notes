#!/usr/bin/env python3
"""Exact fourth-moment identities and deterministic seven-frequency bounds."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'code'))
from calibrate import network_law, correlations, products, fourth_moment, classify


def main():
    checked = 0
    for a, b, g in product((Q(1, 3), Q(1, 2), Q(2, 3)),
                           (Q(1, 4), Q(3, 4)), (Q(1, 10), Q(1, 2), Q(4, 5))):
        c, d = Q(2, 5), Q(3, 5)
        p = (Q(1, 2), Q(2, 3), Q(3, 4), Q(4, 5))
        law = network_law(a, b, c, d, g, p)
        r, m = correlations(law), fourth_moment(law)
        k = p[0] * p[1] * p[2] * p[3]
        w = products(r)
        assert m == k * (g * a * c + (1 - g) * b * d)
        assert m + w[2] == w[0] + w[1]
        assert m - max(w) == k * min(g * a * c * (1 - b * b),
                                    (1 - g) * b * d * (1 - a * a)) > 0
        odd = sum(v for s, v in law.items() if sum(s) % 2)
        assert m == 1 - 2 * odd
        checked += 1

    cycle = network_law(Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 10), [Q(1, 2)] * 4)
    tree = network_law(Q(1, 2), Q(2, 3), Q(3, 4), Q(1, 2), Q(1), [Q(1, 2)] * 4)
    # The third fixture is independently replayed as a literal rooted law by
    # verify_collision.py. Its fourth moment equals its displayed tree product.
    triangle_r = [Q(1, 196), Q(1, 28), Q(1, 28), Q(1, 28), Q(1, 28), Q(1, 100)]
    fixtures = [('cycle', correlations(cycle), fourth_moment(cycle)),
                ('tree', correlations(tree), fourth_moment(tree)),
                ('triangle', triangle_r, Q(1, 19600))]
    assert fourth_moment(tree) == products(correlations(tree))[0]
    perturbations = 0
    for kind, r, m in fixtures:
        w = products(r)
        score = m - max(w)
        assert (score > 0) == (kind == 'cycle')
        for eta in (Q(1, 100000), Q(1, 1000), Q(1, 200)):
            for signs in product((-1, 0, 1), repeat=7):
                R = [x + 2 * eta * e for x, e in zip(r, signs[:6])]
                M = m + 2 * eta * signs[6]
                assert max(map(abs, R)) <= 1 and abs(M) <= 1
                W = products(R)
                S = M - max(W)
                assert max(abs(x - y) for x, y in zip(w, W)) <= 4 * eta
                assert abs(S - score) <= 6 * eta
                if S > 6 * eta:
                    assert score > 0
                if score > 12 * eta:
                    assert S > 6 * eta
                if score <= 0:
                    assert S <= 6 * eta
                gap = sorted(W)[1] - min(W)
                if S > 6 * eta and gap > 8 * eta:
                    assert W.index(min(W)) == w.index(min(w))
                perturbations += 1
        output = classify(r, Q(1, 100000), m)['parity_calibration']
        assert (output['call'] == 'cycle_certificate') == (kind == 'cycle')

    report = dict(status='passed', arithmetic='exact rational',
                  literal_fourth_moment_laws=checked, null_fixtures=2,
                  seven_frequency_perturbations=perturbations,
                  lean_compilation='not run')
    (ROOT / 'checks/parity_results.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
