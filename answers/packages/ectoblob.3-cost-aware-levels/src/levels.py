"""Exact cost calibration for the post-star ECToBlob selection path."""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import accumulate
from typing import Callable

Q = Fraction
Edges = frozenset


@dataclass(frozen=True)
class Step:
    retained: Edges
    p: Q


@dataclass(frozen=True)
class Scenario:
    star: tuple
    truth: Edges
    trace: Callable
    mass: Q
    false_edge_cost: Q = Q(1)
    missed_edge_cost: Q = Q(1)

    def loss(self, edges):
        return (self.false_edge_cost * len(edges - self.truth)
                + self.missed_edge_cost * len(self.truth - edges))


@dataclass(frozen=True)
class Batch:
    scenarios: tuple[Scenario, ...]
    alpha_band: tuple[Q, Q] | None = None
    beta_band: tuple[Q, Q] | None = None
    weight: Q = Q(1)


@dataclass(frozen=True)
class Fit:
    levels: tuple[tuple[Q, Q], ...]
    risk: Q


def source_trace_from_release(tree_list):
    """Discard retained pre-star diagnostic row, before paper-rule selection."""
    result = tuple(tree_list)
    if len(result) < 2:
        raise ValueError("expected a pre-star row and at least one post-star row")
    return result[1:]


def choose(trace, alpha, rule):
    if rule == "early":
        return next(step for step in trace if step.p >= alpha)
    if rule == "late":
        return trace[1 + max((i for i, step in enumerate(trace) if step.p < alpha), default=-1)]
    raise ValueError("expected early or late")


def _check_scenario(scenario):
    edges = {edge for edge, _ in scenario.star}
    if len(edges) != len(scenario.star) or not scenario.truth <= edges:
        raise ValueError("expected unique candidate edges spanning true splits")
    if any(not 0 <= score <= 1 for _, score in scenario.star):
        raise ValueError("star scores must lie in [0,1]")
    if min(scenario.mass, scenario.false_edge_cost, scenario.missed_edge_cost) < 0:
        raise ValueError("masses and edge costs must be nonnegative")


def _check_batch(batch):
    for scenario in batch.scenarios:
        _check_scenario(scenario)
    if not batch.scenarios or sum(s.mass for s in batch.scenarios) != 1 or batch.weight < 0:
        raise ValueError("expected scenario masses summing to one and nonnegative weight")
    if any(not 0 < band[0] <= band[1] < 1 for band in (batch.alpha_band, batch.beta_band)
           if band is not None):
        raise ValueError("use nonempty closed threshold bands inside (0,1)")


def _inside(value, band):
    return 0 < value < 1 if band is None else band[0] <= value <= band[1]


def _validate_path(trace, retained):
    if not trace or trace[0].retained != retained or trace[-1] != Step(frozenset(), Q(1)):
        raise ValueError("trace must begin after star contractions and end with p=1")
    if any(not 0 <= step.p <= 1 for step in trace):
        raise ValueError("tree scores must lie in [0,1]")
    if any(not old.retained > new.retained for old, new in zip(trace, trace[1:])):
        raise ValueError("every step must strictly contract some original edges")


def threshold_traces(batches):
    """Global beta grid and every unique post-star trace used on it."""
    beta_points = {x for batch in batches for x in (batch.beta_band or ())}
    beta_points.update(p for batch in batches for scenario in batch.scenarios
                       for _, p in scenario.star if 0 < p < 1)
    if any(batch.beta_band is None for batch in batches):
        beta_points.add(min(beta_points, default=Q(1))/2)
    betas = sorted(beta_points)
    alphas = {x for batch in batches for x in (batch.alpha_band or ())}
    paths = []
    for batch in batches:
        row = []
        caches = [{} for _ in batch.scenarios]
        for beta in betas:
            if not _inside(beta, batch.beta_band):
                row.append(None)
                continue
            traces = []
            for scenario, cache in zip(batch.scenarios, caches):
                retained = frozenset(edge for edge, p in scenario.star if p <= beta)
                if retained not in cache:
                    trace = tuple(scenario.trace(retained))
                    _validate_path(trace, retained)
                    cache[retained] = trace
                    alphas.update(step.p for step in trace if 0 < step.p < 1)
                traces.append(cache[retained])
            row.append(tuple(traces))
        paths.append(row)
    if any(batch.alpha_band is None for batch in batches):
        alphas.add((1 + max(alphas, default=Q(0)))/2)
    return sorted(alphas), betas, paths


def loss_intervals(trace, scenario, rule):
    """Ordered right endpoints of alpha intervals and their loss, with <= ties."""
    if rule == "early":
        record = -1
        for step in trace:
            if step.p > record:
                yield step.p, scenario.loss(step.retained)
                record = step.p
    else:
        right = Q(1)
        pieces = []
        for i in range(len(trace)-2, -1, -1):
            if trace[i].p < right:
                pieces.append((right, scenario.loss(trace[i+1].retained)))
                right = trace[i].p
        pieces.append((right, scenario.loss(trace[0].retained)))
        yield from reversed(pieces)


def _risk_column(alpha_grid, batch, traces, rule):
    differences = [Q(0)] * (len(alpha_grid)+1)
    for trace, scenario in zip(traces, batch.scenarios):
        start = 0
        for end, loss in loss_intervals(trace, scenario, rule):
            stop = bisect_right(alpha_grid, end)
            if start < stop:
                value = batch.weight * scenario.mass * loss
                differences[start] += value
                differences[stop] -= value
            start = stop
    return [risk if _inside(alpha, batch.alpha_band) else None
            for alpha, risk in zip(alpha_grid, accumulate(differences))]


def risks_on_grid(batches, rule):
    """Risk arrays indexed by beta first and alpha second."""
    alphas, betas, paths = threshold_traces(batches)
    grids = []
    for batch, row in zip(batches, paths):
        grids.append([_risk_column(alphas, batch, traces, rule) if traces is not None
                      else [None]*len(alphas)
                      for traces in row])
    return alphas, betas, grids


def _suffix_minimum(costs):
    """Minimum labeled cost over an upper-right coordinate rectangle."""
    rows, cols = len(costs), len(costs[0])
    out = [[None]*(cols+1) for _ in range(rows+1)]
    for i in range(rows-1, -1, -1):
        for j in range(cols-1, -1, -1):
            here = (costs[i][j], (i, j)) if costs[i][j] is not None else None
            options = [x for x in (here, out[i+1][j], out[i][j+1]) if x is not None]
            out[i][j] = min(options, default=None)
    return out


def optimal_schedule(batches, rule="early"):
    """Minimize expected weighted edge loss over nonincreasing level pairs."""
    batches = tuple(batches)
    if not batches or rule not in ("early", "late"):
        raise ValueError("expected nonempty schedule and early or late")
    for batch in batches:
        _check_batch(batch)
    alphas, betas, grids = risks_on_grid(batches, rule)
    costs = grids[0]
    pointers = []
    for risk in grids[1:]:
        suffix = _suffix_minimum(costs)
        pointers.append(suffix)
        costs = [
            [loss + suffix[i][j][0] if loss is not None and suffix[i][j] is not None
             else None for j, loss in enumerate(row)]
            for i, row in enumerate(risk)
        ]
    best = _suffix_minimum(costs)[0][0]
    if best is None:
        raise ValueError("bands allow no nonincreasing schedule")
    risk, (i, j) = best
    schedule = [(alphas[j], betas[i])]
    for suffix in reversed(pointers):
        _, (i, j) = suffix[i][j]
        schedule.append((alphas[j], betas[i]))
    return Fit(tuple(reversed(schedule)), risk)
