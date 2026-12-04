"""Certified maternal-history and pruned-envelope probabilities."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from math import comb, factorial, prod
from pathlib import Path


GRID = 2**96


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    @staticmethod
    def make(lo, hi):
        lower = Q(lo) * GRID
        upper = Q(hi) * GRID
        return Box(Q(lower.numerator // lower.denominator, GRID),
                   Q(-(-upper.numerator // upper.denominator), GRID))

    @staticmethod
    def exact(value):
        return Box(Q(value), Q(value))

    def __add__(self, other):
        return Box.make(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Box.make(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        corners = [a * b for a, b in product((self.lo, self.hi), (other.lo, other.hi))]
        return Box.make(min(corners), max(corners))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ValueError("denominator needs strictly positive lower endpoint")
        return self * Box.make(1 / other.hi, 1 / other.lo)

    def nonnegative(self):
        return Box(max(Q(0), self.lo), max(Q(0), self.hi))

    def probability(self):
        assert self.lo <= 1 and self.hi >= 0
        return Box(max(Q(0), self.lo), min(Q(1), self.hi))

    def contains(self, exact):
        if isinstance(exact, Box):
            return self.lo <= exact.lo <= exact.hi <= self.hi
        return self.lo <= exact <= self.hi

    def outward_decimal(self):
        scale = 10**12
        lower = self.lo * scale
        upper = self.hi * scale
        def as_decimal(n):
            sign = "-" if n < 0 else ""
            whole, fractional = divmod(abs(n), scale)
            return f"{sign}{whole}.{fractional:012d}"
        return [as_decimal(lower.numerator // lower.denominator),
                as_decimal(-(-upper.numerator // upper.denominator))]


ONE = Box.exact(1)
ZERO = Box.exact(0)


@cache
def exp_minus(x):
    """Outward enclosure of exp(-x), for nonnegative rational x."""
    assert x >= 0
    if x == 0:
        return ONE
    levels = 0
    while x > 1:
        x /= 2
        levels += 1
    term = total = Q(1)
    for j in range(1, 49):
        term *= x / j
        total += term
    tail = (term * x / 49) / (1 - x / 50)
    result = Box.make(1 / (total + tail), 1 / total)
    for _ in range(levels):
        result = (result * result).probability()
    return result


def exp_minus_box(x):
    x = x.nonnegative()
    return Box(exp_minus(x.hi).lo, exp_minus(x.lo).hi)


def integral_step(i_recur, fvals, h):
    """One ordered integral, using monotone cumulative state and factor extrema."""
    out = [ZERO]
    for i, (a, b) in enumerate(zip(fvals, fvals[1:])):
        inc = Box.make(h * i_recur[i].lo * min(a.lo, b.lo),
                       h * i_recur[i + 1].hi * max(a.hi, b.hi))
        out.append(out[-1] + inc)
    return out


@cache
def terminal_masses(lam, mu, T, rate, max_copies, subdivisions):
    """Terminal masses for exact surviving count and all survivors distinct at top."""
    lam, mu, T, rate = map(Q, (lam, mu, T, rate))
    assert min(lam, mu, T, rate) >= 0 and max_copies >= 1 and subdivisions >= 1
    r = lam + mu
    h = T / subdivisions
    grid = [i * h for i in range(subdivisions + 1)]
    survive = exp_minus(mu * T)
    if r == 0:
        return (ONE,) + (ZERO,) * (max_copies - 1)
    integral_b = [Box.exact(mu / r) * (
        Box.exact(t) - (exp_minus(r * (T - t)) - exp_minus(r * T)) /
        Box.exact(r)).nonnegative() for t in grid]
    killed = [exp_minus_box(Box.exact(lam) * (Box.exact(t) - inte))
              for t, inte in zip(grid, integral_b)]
    death_density = [Box.exact(mu) * exp_minus(mu * t) * weight
                     for t, weight in zip(grid, killed)]

    @cache
    def ordered(k, m):
        cur = [ONE] * len(grid)
        for j in range(1, k + 1):
            v = [exp_minus(r * (T - t) + rate * (m + k - j) * t) for t in grid]
            cur = integral_step(cur, v, h)
        return cur

    output = []
    for j in range(1, max_copies + 1):
        alive = survive * killed[-1] * Box.exact(lam**(j - 1)) * ordered(j - 1, 1)[-1]
        if mu == 0:
            output.append(alive.probability())
            continue
        death = ordered(j, 0)
        recovered = integral_step(death, death_density, h)[-1] * Box.exact(lam**j)
        output.append((alive + recovered).probability())
    return tuple(output)


def omitted_mass(mean, cutoff, weighted):
    """Uniform tail bound for more than cutoff latent mother births."""
    n = cutoff + 1
    ratio = Q(mean) / (n + 1)
    if weighted:
        ratio *= Q(n + 2, n + 1)**4
    if ratio >= 1:
        raise ValueError("increase cutoff to bound the Poisson tail")
    first = exp_minus(mean).hi * mean**n / factorial(n)
    if weighted:
        first *= (1 + n)**4
    return first / (1 - ratio)


def strict_event(lam, mu, T, rates, inner, inner_rates, cutoff, subdivisions, minimum):
    """Bounds for all four species, strict history, and no mergers below the root."""
    masses = [terminal_masses(lam, mu, t, c, cutoff + 1, subdivisions)
              for t, c in zip(T, rates)]
    total = ZERO
    weighted = ZERO
    for inds in product(range(cutoff + 1), repeat=4):
        if sum(i > 0 for i in inds) < minimum:
            continue
        j = [i + 1 for i in inds]
        factor = exp_minus((lam + mu) * sum(inner) +
                           inner_rates[0] * inner[0] * comb(j[0] + j[1], 2) +
                           inner_rates[1] * inner[1] * comb(j[2] + j[3], 2))
        for value, index in zip(masses, inds):
            factor = factor * value[index]
        total = total + factor
        weighted = weighted + Box.exact(prod(j)) * factor
    average = lam * sum(T)
    tail = omitted_mass(average, cutoff, False)
    weighted_tail = omitted_mass(average, cutoff, True)
    return (Box.make(total.lo, min(Q(1), total.hi + tail)),
            Box.make(weighted.lo, weighted.hi + weighted_tail))


def offspring(lam, mu, T):
    """Survival and conditional-positive geometric tail for a birth-death lineage."""
    x = lam - mu
    if x == 0:
        return (ONE / Box.exact(1 + lam * T), Box.exact(lam * T / (1 + lam * T)))
    if x > 0:
        v = exp_minus(x * T)
        d = Box.exact(lam) - Box.exact(mu) * v
        return Box.exact(x) / d, Box.exact(lam) * (ONE - v) / d
    v = exp_minus(-x * T)
    d = Box.exact(mu) - Box.exact(lam) * v
    return (Box.exact(-x) * v) / d, Box.exact(lam) * (ONE - v) / d


def generate(parameters, z):
    a, b = parameters
    return (ONE - a * (ONE-z) / (ONE-b*z)).probability()


def derivative(parameters, z):
    a, b = parameters
    denom = ONE - b*z
    return a * (ONE-b) / (denom*denom)


def tail_probability(q, minimum):
    total = ZERO
    for marked in product((False, True), repeat=len(q)):
        if sum(marked) < minimum:
            continue
        term = ONE
        for present, p in zip(marked, q):
            term = term * (p if present else ONE - p)
        total = total + term
    return total.probability()


def pruned_envelope(lam, mu, T, inner, minimum):
    """Exact count envelope allowing hidden inner duplications pruned by loss."""
    tip = [offspring(lam, mu, t) for t in T]
    stem = [offspring(lam, mu, t) for t in inner]
    before = ONE
    for side, (ap, bp) in enumerate(zip(tip[::2], tip[1::2])):
        a, b = ap[0], bp[0]
        before = before * derivative(stem[side], (ONE-a)*(ONE-b)) * a * b
    q = [term[1] for term in tip]
    ordinary = before * tail_probability(q, minimum)
    mean_prod = ONE
    weights = []
    for p in q:
        mean_prod = mean_prod / (ONE - p)
        weights.append((ONE - (ONE-p)*(ONE-p)).probability())
    weighted = before * mean_prod * tail_probability(weights, minimum)

    # Inclusion-exclusion for the probability of four observed species under all histories.
    total_present = ZERO
    for absent in product((False, True), repeat=4):
        mass = ONE
        for side in range(2):
            z = ONE
            for i in (2*side, 2*side+1):
                if absent[i]:
                    z = z * (ONE - tip[i][0])
            mass = mass * generate(stem[side], z)
        total_present = total_present - mass if sum(absent) % 2 else total_present + mass
    return ordinary.probability(), weighted.nonnegative(), total_present.probability()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    inp = json.loads(args.input.read_text())
    lam, mu = Q(inp["duplication_rate"]), Q(inp["loss_rate"])
    T, inner, rates, inner_rates = (tuple(map(Q, inp[key])) for key in
                                   ("terminal_lengths", "internal_lengths",
                                    "terminal_pair_rates", "internal_pair_rates"))
    if (len(T), len(inner), len(rates), len(inner_rates)) != (4, 2, 4, 2):
        raise ValueError("expected four terminals and two internals")
    if min(lam, mu, *T, *inner, *rates, *inner_rates) < 0:
        raise ValueError("times and rates must be nonnegative")
    cutoff = inp.get("cutoff", 6)
    subdivisions = inp.get("subdivisions", 96)
    minimum = inp.get("minimum_multicopy_terminals", 2)
    if not 1 <= minimum <= 4 or cutoff < 0 or subdivisions < 1:
        raise ValueError("invalid threshold, cutoff or subdivision count")
    event, mass = strict_event(lam, mu, T, rates, inner, inner_rates,
                               cutoff, subdivisions, minimum)
    envelope, envelope_weight, all_present = pruned_envelope(lam, mu, T, inner, minimum)
    results = {"strict_probability": event,
               "strict_quartet_mass": mass,
               "pruned_count_envelope": envelope,
               "pruned_quartet_mass_envelope": envelope_weight,
               "all_species_present": all_present}
    if all_present.lo > 0:
        results["strict_probability_given_presence"] = (event / all_present).probability()
        results["pruned_count_envelope_given_presence"] = (envelope / all_present).probability()
    print(json.dumps({k: b.outward_decimal() for k, b in results.items()}, indent=2))


if __name__ == "__main__":
    main()
