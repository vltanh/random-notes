"""Exact checks of the maternal-history enclosure."""

from fractions import Fraction as Q
from math import comb, factorial

from history_bounds import (
    Box, ONE, exp_minus, omitted_mass, offspring, pruned_envelope, strict_event,
    tail_probability, terminal_masses,
)


def box_power(b, n):
    out = ONE
    for _ in range(n):
        out = out * b
    return out


def no_loss_fixtures():
    cases = 0
    for lam, T in [(Q(1, 7), Q(3, 2)), (Q(2, 3), Q(4, 3)),
                   (Q(2), Q(1)), (Q(0), Q(1))]:
        for j, bound in enumerate(terminal_masses(lam, Q(0), T, Q(0), 6, 48), 1):
            exponent = exp_minus(lam * T)
            expected = exponent * box_power(ONE - exponent, j - 1) / Box.exact(factorial(j - 1))
            assert bound.contains(expected), (lam, T, j, bound, expected)
            cases += 1
        same_rate = terminal_masses(lam, Q(0), T, lam, 2, 48)[1]
        expected = Box.exact(lam * T) * exp_minus(2 * lam * T)
        assert same_rate.contains(expected)
        cases += 1
    print(f"Verified {cases} closed-form no-loss maternal masses.")


def positive_loss_fixtures():
    mu = Q(2, 5)
    assert terminal_masses(Q(0), mu, Q(2), Q(1), 2, 20)[0].contains(exp_minus(2 * mu))
    assert terminal_masses(Q(0), mu, Q(2), Q(1), 2, 20)[1].hi == 0
    T, inner = (Q(1),) * 4, (Q(1, 4),) * 2
    env, wt, present = pruned_envelope(Q(0), mu, T, inner, 2)
    assert env.hi == wt.hi == 0
    expected = exp_minus(mu * (sum(T) + sum(inner)))
    assert present.contains(expected)
    a, b = offspring(Q(1, 3), Q(1, 3), Q(3, 2))
    assert a.contains(Q(2, 3)) and b.contains(Q(1, 3))
    equal = tail_probability([b]*4, 2)
    assert equal.contains(sum(comb(4,j)*Q(1,3)**j * Q(2,3)**(4-j) for j in range(2, 5)))
    print("Verified pure-loss and critical birth–death special cases.")


def check_envelope():
    T, internal = (Q(1),) * 4, (Q(1,4),) * 2
    lam, mu = Q(1, 5), Q(1, 10)
    widths, inner_widths = tuple(map(Q, (1,2,1,2))), (Q(1),) * 2
    coarse = strict_event(lam, mu, T, widths, internal, inner_widths, 8, 24, 2)
    fine = strict_event(lam, mu, T, widths, internal, inner_widths, 8, 48, 2)
    assert all(a.contains(b) for a,b in zip(coarse,fine))
    env, expected, present = pruned_envelope(lam, mu, T, internal, 2)
    assert fine[0].hi < env.lo and fine[1].hi < expected.lo
    assert present.lo > Q(1, 2)
    narrow = strict_event(lam, mu, T, tuple(20*c for c in widths),
                          internal, inner_widths, 8, 48, 2)
    assert narrow[0].hi < fine[0].lo / 10
    mean = lam * sum(T)
    assert omitted_mass(mean, 8, False) < Q(1, 10**6)
    assert omitted_mass(mean, 8, True) < Q(1, 200)
    subcritical = [offspring(Q(1, 10), Q(2), x)[1] for x in T]
    assert all(x.hi < Q(1, 20) for x in subcritical)
    assert tail_probability(subcritical, 2).hi <= Q(6, 400)
    print("Verified interval refinement, both pruned envelopes and the narrower-width example.")


if __name__ == "__main__":
    no_loss_fixtures()
    positive_loss_fixtures()
    check_envelope()
