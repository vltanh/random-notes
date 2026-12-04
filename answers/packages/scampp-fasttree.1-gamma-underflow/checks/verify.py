"""Standard-library checks for the exponent rule and independent likelihood."""

from itertools import product
from math import exp, frexp, isclose, isfinite, ldexp, log
from sys import float_info

from reference import NINF, RATES, STATES, attach, likelihood, log_sum_exp, make_tree, parse_fixture_jplace, pull


def check_rules():
    tested = 0
    # Values span zeros, subnormals, the pruning threshold, and normal mantissas.
    grid = (0.0, 2.0**-1074, 2.0**-500, 2.0**-53, 2.0**-51, 2.0**-50, 0.5, 1.0)
    for values in product(grid, repeat=4):
        for threshold in (-50, -10):
            shift_candidates = [frexp(x)[1] for x in values if x > 0]
            if shift_candidates and max(shift_candidates) < threshold and 0.0 in values:
                # The native rule performs no scaling while the corrected selector triggers.
                assert pull(values, 0, threshold) == (values, 0)
                shifted, exp2 = pull(values, 0, threshold, skip_zero=True)
                assert 0.5 <= max(shifted) < 1
                assert [ldexp(x, exp2) for x in shifted] == list(values)
            if 0.0 not in values:
                assert pull(values, 0, threshold) == pull(values, 0, threshold, skip_zero=True)
            tested += 1
    assert pull((0.0, 0.0), -123, skip_zero=True) == ((0.0, 0.0), -123)
    return tested


def scalar_trace(skip_zero):
    # Initially both categories are positive. Multipliers are exactly representable.
    values = (1.0, 1.0)
    exponent = 0
    first_zero = None
    for iteration in range(1, 601):
        values = (ldexp(values[0], -50), ldexp(values[1], -2))
        values, exponent = pull(values, exponent, skip_zero=skip_zero)
        if values[0] == 0 and first_zero is None:
            first_zero = iteration
    return values, exponent, first_zero


def direct_three_tip(root, rates):
    """Explicit sum over ancestral states for a three-tip rotated site."""
    total = 0.0
    for rate in rates:
        diff = (1 - exp(-4 * rate * root.children[0].length / 3)) / 4
        same = 1 - 3 * diff
        for state in STATES:
            probability = 1 / 4 / len(rates)
            for tip in (0, 1, 2):
                probability *= same if tip == state else diff
            total += probability
    return 16 * log(total)


def main():
    assert float_info.radix == 2 and float_info.mant_dig == 53
    count = check_rules()
    lost, _, first_bad = scalar_trace(False)
    kept, exponent, first_fixed = scalar_trace(True)
    assert lost == (0, 0) and kept[0] == 0 and kept[1] > 0
    assert first_bad == first_fixed == 22
    log_exact = log_sum_exp((-30000 * log(2), -1200 * log(2))) - log(2)
    log_fixed = log(kept[1]) + exponent * log(2) - log(2)
    assert isclose(log_fixed, log_exact, abs_tol=5e-13)

    root = make_tree(3)
    for rates in RATES.values():
        assert isclose(likelihood(root, rates), direct_three_tip(root, rates), abs_tol=1e-10)
    assert likelihood(root, (0.0,)) == NINF
    tree = parse_fixture_jplace("(T0:0.01{0},T1:0.01{1},T2:0.01{2}){3};")
    assert likelihood(tree, (1.0,)) == likelihood(root, (1.0,))
    placed = attach(tree, 0, 0.0, 0.0)
    assert likelihood(placed, (1.0,)) == likelihood(tree, (1.0,))
    for tips in (128, 256, 1024, 4096):
        assert isfinite(likelihood(make_tree(tips), RATES["gamma-0.05"]))
    print(f"Checked {count} exponent cases, scalar loss/rescue, four explicit 3-tip sums and four finite trees")


if __name__ == "__main__":
    main()
