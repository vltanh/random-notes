"""Replay lineage-count and partition formulas using the standard library."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, exp, expm1, isclose, log, sqrt


def propagate(start, duration, rate, transitions, diagonal):
    """Apply a finite Feynman-Kac semigroup by a nonnegative series."""
    if duration == 0:
        return start
    # Split long intervals to avoid underflow in the leading Poisson term.
    pieces = max(1, int(rate * duration / 12) + 1)
    step = duration / pieces
    for _ in range(pieces):
        weight = exp(-rate * step)
        power = start
        answer = defaultdict(float)
        for order in range(75):
            for state, value in power.items():
                answer[state] += weight * value
            new_power = defaultdict(float)
            for state, value in power.items():
                outgoing = transitions(state)
                retain = 1 + (diagonal(state) - sum(outgoing.values())) / rate
                assert retain >= -1e-14
                new_power[state] += value * max(0.0, retain)
                for target, event_rate in outgoing.items():
                    new_power[target] += value * event_rate / rate
            power = new_power
            weight *= rate * step / (order + 1)
        start = dict(answer)
    return start


def color_deaths(state):
    outgoing = {}
    for color, number in enumerate(state):
        if number > 1:
            target = list(state)
            target[color] -= 1
            outgoing[tuple(target)] = comb(number, 2)
    return outgoing


def exposure(k, tip, internal, mixing):
    initial = (k, k, k)
    initial_mass = propagate({initial: 1.0}, tip, 3 * comb(k, 2) + 1,
                             color_deaths, lambda _: 0)
    return propagate(initial_mass, internal, 3 * comb(k, 2) + k * k + 1,
                     color_deaths,
                     lambda n: -n[0] * (mixing * n[1] + (1 - mixing) * n[2]))


@lru_cache(maxsize=None)
def root_sister_win(number):
    a, b, _ = number
    return (a * b + sum(rate * root_sister_win(target)
                        for target, rate in color_deaths(number).items())) / comb(sum(number), 2)


def formulae(k, tip, internal):
    survival_mass = exposure(k, tip, internal, 1)
    survival = sum(survival_mass.values())
    affinity = sum(exposure(k, tip, internal, 0.5).values())
    vote_win = 1 - survival + sum(mass * root_sister_win(state)
                                  for state, mass in survival_mass.items())
    vote_loss = (1 - vote_win) / 2
    vote_exponent = -log(vote_loss + 2 * sqrt(vote_win * vote_loss))
    return -log(survival), -log(affinity), vote_exponent


@lru_cache(maxsize=None)
def merges(blocks, phase):
    result = defaultdict(int)
    for i, j in combinations(range(len(blocks)), 2):
        left, right = blocks[i], blocks[j]
        union = tuple(x + y for x, y in zip(left, right))
        if phase == 0 and sum(x > 0 for x in union) > 1:
            continue
        if phase == 1 and union[2] and (union[0] or union[1]):
            continue
        successor = [block for index, block in enumerate(blocks) if index not in (i, j)]
        result[tuple(sorted(successor + [union]))] += 1
    return dict(result)


def weight(blocks, k, summary):
    same_ab = sum(block[0] * block[1] for block in blocks)
    same_ac = sum(block[0] * block[2] for block in blocks)
    if summary == "STEAC":
        return (same_ac - same_ab) / (k * k)
    return int(same_ab == 0) - int(same_ac == 0)


def mean_mgf(k, tip, internal, summary, s):
    singleton = ((0, 0, 1),) * k + ((0, 1, 0),) * k + ((1, 0, 0),) * k
    terminal = propagate({singleton: 1.0}, tip, 3 * comb(k, 2) + 1,
                         lambda p: merges(p, 0), lambda _: 0)
    tilted = propagate(terminal, internal, comb(3 * k, 2) + abs(s) + 1,
                       lambda p: merges(p, 1), lambda p: s * weight(p, k, summary))

    @lru_cache(maxsize=None)
    def root(blocks):
        if len(blocks) == 1:
            return 1.0
        dividend = sum(rate * root(target) for target, rate in merges(blocks, 2).items())
        divisor = comb(len(blocks), 2) - s * weight(blocks, k, summary)
        assert divisor > 0
        return dividend / divisor

    return sum(mass * root(state) for state, mass in tilted.items())


def mean_exponent(k, tip, internal, summary):
    left, right = 0.0, 1.0
    for _ in range(42):
        low = (2 * left + right) / 3
        high = (left + 2 * right) / 3
        if mean_mgf(k, tip, internal, summary, low) < mean_mgf(k, tip, internal, summary, high):
            right = high
        else:
            left = low
    return -log(mean_mgf(k, tip, internal, summary, (left + right) / 2))


def k2_pair_survival(tip, internal):
    """Independent closed forms obtained by integrating through first color death."""
    tip_two = exp(-tip)
    one_one = exp(-internal)
    two_one = (exp(-internal) + exp(-3 * internal)) / 2
    two_two = 7 * exp(-6 * internal) / 15 + exp(-internal) / 5 + exp(-3 * internal) / 3
    return ((1 - tip_two) ** 2 * one_one
            + 2 * tip_two * (1 - tip_two) * two_one + tip_two ** 2 * two_two)


def main():
    clock_checks = 0
    for tip in (0, 0.05, 0.4, 2):
        for internal in (0.01, 0.05, 0.2, 0.5, 2):
            glass, optimal, vote = formulae(1, tip, internal)
            assert isclose(glass, internal, abs_tol=2e-13)
            assert isclose(optimal, internal, abs_tol=2e-13)
            discordant = exp(-internal) / 3
            assert isclose(vote, -log(discordant + 2 * sqrt(discordant * (1 - 2 * discordant))),
                           abs_tol=2e-13)
            for tilt in (-0.8, -0.21, 0, 0.23, 0.66, 0.9):
                source = (3 * exp(-tilt * internal) - tilt * tilt * exp(-internal))
                source /= 3 * (1 - tilt * tilt)
                for summary in ("STEAC", "SC"):
                    assert isclose(mean_mgf(1, tip, internal, summary, tilt), source,
                                   rel_tol=2e-13, abs_tol=2e-13)
                    clock_checks += 1
    count_checks = 0
    for tip in (0, 0.05, 0.5, 2):
        for internal in (0.005, 0.05, 0.3, 0.5, 1):
            assert isclose(sum(exposure(2, tip, internal, 1).values()),
                           k2_pair_survival(tip, internal), rel_tol=2e-13)
            past_glass = internal
            for k in (2, 3, 4):
                glass, optimal, vote = formulae(k, tip, internal)
                assert optimal > glass > past_glass - 1e-13
                assert 0 < vote < optimal
                past_glass = glass
                left = sum(exposure(k, tip, internal, 0.2).values())
                right = sum(exposure(k, tip, internal, 0.8).values())
                assert isclose(left, right, abs_tol=2e-13)
                count_checks += 1
    # Takahata (1989), table 2, the two by two entry at t1=t2=.05.
    assert round(1 - sum(exposure(2, 0.05, 0.05, 1).values()), 3) == 0.169
    assert round(1 - sum(exposure(2, 0.5, 0.5, 1).values()), 3) == 0.628
    moment_checks = 0
    for tip in (0, 0.4, 1):
        for internal in (0.1, 0.5, 1):
            epsilon = 1e-5
            for summary in ("STEAC", "SC"):
                assert isclose(mean_mgf(2, tip, internal, summary, 0), 1, abs_tol=2e-13)
                derivative = (mean_mgf(2, tip, internal, summary, epsilon)
                              - mean_mgf(2, tip, internal, summary, -epsilon)) / (2 * epsilon)
                if summary == "STEAC":
                    assert isclose(derivative, -internal, abs_tol=1e-9)
                else:
                    assert derivative < -internal
                moment_checks += 1
    for tip in (0.1, 0.5, 1):
        t = 1e-4
        glass, optimal, _ = formulae(2, tip, t)
        p = exp(-tip)
        coefficient = (1 + 3 * p) * p * (-expm1(-tip)) / 4
        assert isclose((optimal - glass) / (t * t), coefficient, rel_tol=0.002)
    print(f"Roch clock reduction checks: {clock_checks}")
    print(f"Multiple-allele count and likelihood cases: {count_checks}")
    print(f"Partition reward means: {moment_checks}")
    for k in (1, 2, 3):
        values = formulae(k, 0.5, 0.5)
        values += tuple(mean_exponent(k, 0.5, 0.5, summary) for summary in ("SC", "STEAC"))
        print(f"k={k}, a=t=0.5, GLASS/known-time ML/vote/SC/STEAC: "
              + " ".join(f"{value:.7f}" for value in values))


if __name__ == "__main__":
    main()
