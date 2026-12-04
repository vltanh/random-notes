"""Calibrated, on-demand copy-number pair moments for the SCONCE2 model."""

import argparse
from dataclasses import dataclass
import json
from math import exp, log, sqrt
from pathlib import Path

import numpy as np
from scipy.stats import nbinom


def generator(k, alpha, beta, gamma):
    """Hui–Nielsen Eq. (2), in lexicographic adjacent-bin state order."""
    if k < 2 or min(alpha, beta, gamma) < 0 or alpha + beta <= 0:
        raise ValueError("need K >= 2, nonnegative rates and alpha + beta > 0")
    states = np.array([(a, b) for a in range(k + 1) for b in range(k + 1)])
    du, dv = np.moveaxis(states[None, :, :] - states[:, None, :], 2, 0)
    size = np.maximum(np.abs(du), np.abs(dv))
    rate = np.where(size == 1, alpha + beta, beta)
    q = np.where((du == 0) ^ (dv == 0), rate, 0.0)
    q += np.where((du == dv) & (du != 0), gamma * rate, 0.0)
    return q - np.diag(q.sum(axis=1))


@dataclass(frozen=True)
class Interval:
    lo: float
    hi: float

    def __add__(self, rhs):
        return Interval(self.lo + rhs.lo, self.hi + rhs.hi)

    def __sub__(self, rhs):
        return Interval(self.lo - rhs.hi, self.hi - rhs.lo)

    def intersect(self, rhs):
        lo, hi = max(self.lo, rhs.lo), min(self.hi, rhs.hi)
        if lo > hi:
            raise ValueError("empty confidence region")
        return Interval(lo, hi)

    def json(self):
        return [self.lo, self.hi]


class Model:
    """Evolutionary calibration shared across all cells and pairs."""

    def __init__(self, k, alpha, beta, gamma, minimum_terminal, maximum_total):
        if not 0 < minimum_terminal <= maximum_total:
            raise ValueError("need 0 < minimum_terminal <= maximum_total")
        self.width = k + 1
        self.tau = minimum_terminal
        self.upper = maximum_total
        self.q = generator(k, alpha, beta, gamma)
        self.values, self.vectors = np.linalg.eigh(self.q)
        self.root = 2 * (self.width + 1)
        root_coeff = self.vectors[self.root, :-1]
        with np.errstate(divide="ignore"):
            signal = np.log(np.abs(root_coeff)) + self.upper * self.values[:-1]
        chosen = np.argmax(signal)
        self.kappa = -self.values[chosen]
        self.f = self.vectors[:, chosen] / root_coeff[chosen]
        self.f_matrix = self.f.reshape(self.width, self.width)
        self.squared_coeff = self.vectors[self.root, :] * (self.vectors.T @ self.f**2)
        self.lower_mean = exp(-self.kappa * self.upper)
        if not self.lower_mean > 0:
            raise ValueError("time cap exceeds floating-point range for the chosen eigenvalue")
        # A common distribution dominated by every genomic transition row.
        p = self.transition(self.tau).reshape(-1, self.width, self.width)
        conditional = p / p.sum(axis=2, keepdims=True)
        envelope = np.maximum(0, conditional.min(axis=(0, 1)))
        self.rho = min(1.0, max(0.0, 1 - float(envelope.sum())**2))
        self.latent_extrema = float(self.f.min()), float(self.f.max())

    def transition(self, time):
        return (self.vectors * np.exp(time * self.values)) @ self.vectors.T

    def log_h(self, time):
        moment = float(np.dot(self.squared_coeff, np.exp(time * self.values)))
        return 2 * self.kappa * time + log(moment)

    def invert_log_h(self, target, tol=1e-9):
        lo, hi = 0.0, self.upper - self.tau
        if target <= self.log_h(lo):
            return Interval(lo, lo)
        if target >= self.log_h(hi):
            return Interval(hi, hi)
        while hi - lo > tol:
            mid = (lo + hi) / 2
            if mid == lo or mid == hi:
                break
            if self.log_h(mid) < target:
                lo = mid
            else:
                hi = mid
        return Interval(lo, hi)


def categorical_emissions(shape, probability, cuts=None):
    """Build E[state, read bin], searching finite integer cutpoints if needed."""
    shape = np.asarray(shape, float)
    probability = np.asarray(probability, float)
    if shape.ndim != 1 or len(shape) < 2 or shape.shape != probability.shape:
        raise ValueError("need one shape and probability per copy state")
    if not (np.all(shape > 0) and np.all((probability > 0) & (probability < 1))):
        raise ValueError("invalid negative-binomial calibration")
    if len(set(zip(shape, probability))) != len(shape):
        raise ValueError("indistinguishable emission states")
    if cuts is None:
        # Calibrated midpoints tend to be much better scaled than raw-count pivots.
        means = np.sort(shape * (1 - probability) / probability)
        attempts = sorted(set(int((a + b) / 2) for a, b in zip(means, means[1:])))
        columns = [np.ones(len(shape))]
        cuts = []
        # Linearly independent PMFs imply a full rank finite prefix of cumulative
        # columns in exact arithmetic. A cap makes numerical failure explicit.
        for i in dict.fromkeys(attempts + list(range(20000))):
            col = nbinom.cdf(i, shape, probability)
            if np.linalg.matrix_rank(np.column_stack(columns + [col])) > len(columns):
                cuts.append(i)
                columns.append(col)
                if len(columns) == len(shape):
                    break
        else:
            raise ValueError("no numerically independent cutpoints in the search range")
    cuts = tuple(sorted(int(cut) for cut in cuts))
    if len(set(cuts)) != len(shape) - 1 or len(cuts) != len(shape) - 1 or cuts[0] < 0:
        raise ValueError("need K distinct nonnegative integer cutpoints")
    cdf = nbinom.cdf(np.asarray(cuts)[None, :], shape[:, None], probability[:, None])
    matrix = np.diff(np.column_stack((np.zeros(len(shape)), cdf, np.ones(len(shape)))), axis=1)
    dual = np.linalg.solve(matrix, np.eye(len(shape)))
    if not np.isfinite(dual).all() or np.linalg.norm(matrix @ dual - np.eye(len(shape)), np.inf) > 1e-6:
        raise ValueError("numerically unstable emission inverse")
    return cuts, dual


@dataclass
class Scores:
    observed: np.ndarray
    lo: np.ndarray
    hi: np.ndarray
    ages: np.ndarray


def preprocess(model, counts, calibrations, chromosome_lengths=None):
    """Precompute one cell's scores using only within-chromosome blocks."""
    if chromosome_lengths is None:
        return preprocess_chain(model, counts, calibrations)
    if (any(not isinstance(n, int) or n <= 0 for n in chromosome_lengths)
            or sum(chromosome_lengths) != len(counts)):
        raise ValueError("chromosome lengths must be positive integers summing to the window count")
    if not isinstance(calibrations, dict) and len(calibrations) != len(counts):
        raise ValueError("need a calibration per window or one per cell")
    pieces = []
    start = 0
    for length in chromosome_lengths:
        end = start + length
        if length >= 2:
            calibration = calibrations if isinstance(calibrations, dict) else calibrations[start:end]
            pieces.append(preprocess_chain(model, counts[start:end], calibration))
        start = end
    if not pieces:
        raise ValueError("need at least one within-chromosome pair of windows")
    return Scores(*(np.concatenate([getattr(piece, field) for piece in pieces])
                    for field in ("observed", "lo", "hi", "ages")))


def preprocess_chain(model, counts, calibrations):
    """One contiguous chain's adjacent-window scores and observable ranges."""
    counts = np.asarray(counts)
    if counts.ndim != 1 or np.any(counts < 0) or np.any(counts != np.floor(counts)):
        raise ValueError("counts must be a nonnegative integer vector")
    if len(counts) < 2:
        raise ValueError("need at least two windows")
    if isinstance(calibrations, dict):
        cuts, dual = categorical_emissions(
            calibrations["shape"], calibrations["probability"], calibrations.get("cuts"))
        if len(cuts) + 1 != model.width:
            raise ValueError("emission and state counts disagree")
        cats = np.searchsorted(cuts, counts[:len(counts) // 2 * 2], side="left")
        table = dual @ model.f_matrix @ dual.T
        obs = table[cats[::2], cats[1::2]]
        return Scores(obs, np.full(len(obs), table.min()), np.full(len(obs), table.max()), np.arange(len(obs)))
    if len(calibrations) != len(counts):
        raise ValueError("need a calibration per window or one per cell")
    selected = []
    by_calibration = {}
    for read, calibration in zip(counts, calibrations):
        signature = (tuple(calibration["shape"]), tuple(calibration["probability"]),
                     tuple(calibration.get("cuts", ())))
        if signature not in by_calibration:
            by_calibration[signature] = categorical_emissions(
                signature[0], signature[1], signature[2] or None)
        cuts, dual = by_calibration[signature]
        if len(cuts) + 1 != model.width:
            raise ValueError("emission and state counts disagree")
        selected.append((int(np.searchsorted(cuts, read, side="left")), signature))
    obs, lo, hi = [], [], []
    tables = {}
    for i in range(0, len(selected) - 1, 2):
        row, a = selected[i]
        col, b = selected[i + 1]
        if (a, b) not in tables:
            left, right = by_calibration[a][1], by_calibration[b][1]
            table = left @ model.f_matrix @ right.T
            tables[a, b] = table, table.min(), table.max()
        table, low, high = tables[a, b]
        obs.append(table[row, col])
        lo.append(low)
        hi.append(high)
    return Scores(np.array(obs), np.array(lo), np.array(hi), np.arange(len(obs)))


def product_bounds(lo_a, hi_a, lo_b, hi_b):
    corners = np.array([lo_a * lo_b, lo_a * hi_b, hi_a * lo_b, hi_a * hi_b])
    return corners.min(axis=0), corners.max(axis=0)


def moment_interval(observed, emission_range, hidden_range, ages, rho, delta, stationary):
    """One weighted moment and a two-sided radius using a marginal error budget."""
    if rho >= 1:
        return float(np.mean(observed)), float("inf")
    factor = 1 + rho / (1 - rho**2)
    proxy = emission_range**2 + (hidden_range * factor)**2
    inv = 1 / proxy
    weights = inv / inv.sum()
    variance_proxy = float(np.dot(weights**2, proxy))
    radius = sqrt(variance_proxy * log(2 / delta) / 2)
    if not stationary:
        radius += hidden_range * float(np.dot(weights, rho ** (2 * ages)))
    return float(np.dot(weights, observed)), radius


def query(model, cell_a, cell_b, delta=0.05, stationary=False, tol=1e-9, rho_bound=None):
    """Return point triplet and marginal intervals, in timer units of the calibrated Q."""
    if not np.array_equal(cell_a.ages, cell_b.ages):
        raise ValueError("the cells must share the same ordered windows")
    if not 0 < delta < 1 or not tol > 0:
        raise ValueError("need 0 < delta < 1 and tol > 0")
    rho = model.rho if rho_bound is None else rho_bound
    if not 0 <= rho <= 1:
        raise ValueError("rho_bound must lie in [0,1]")
    fmin, fmax = model.latent_extrema
    vmin, vmax = product_bounds(fmin, fmax, fmin, fmax)
    prod_lo, prod_hi = product_bounds(cell_a.lo, cell_a.hi, cell_b.lo, cell_b.hi)
    stats = [
        (cell_a.observed, cell_a.hi - cell_a.lo, fmax - fmin),
        (cell_b.observed, cell_b.hi - cell_b.lo, fmax - fmin),
        (cell_a.observed * cell_b.observed, prod_hi - prod_lo, vmax - vmin),
    ]
    (ua, ra), (ub, rb), (v, rv) = [
        moment_interval(obs, width, latent, cell_a.ages, rho, delta / 3, stationary)
        for obs, width, latent in stats
    ]

    def time(u):
        return -log(u) / model.kappa

    ua_clip = float(np.clip(ua, model.lower_mean, exp(-model.kappa * model.tau)))
    ub_clip = float(np.clip(ub, model.lower_mean, exp(-model.kappa * model.tau)))
    t_a, t_b = time(ua_clip), time(ub_clip)
    target = log(v) - (log(ua_clip) + log(ub_clip)) if v > 0 else float("-inf")
    c = model.invert_log_h(target, tol)
    shared = max(0.0, min((c.lo + c.hi) / 2, t_a - model.tau, t_b - model.tau))
    result = {
        "point": {"shared": shared, "left": t_a - shared, "right": t_b - shared,
                  "distance": t_a + t_b - 2 * shared},
        "moment_radii": [rad if np.isfinite(rad) else None for rad in (ra, rb, rv)],
        "rho_bound": rho,
    }
    feasible_mean = Interval(model.lower_mean, exp(-model.kappa * model.tau))
    try:
        a = Interval(ua - ra, ua + ra).intersect(feasible_mean)
        b = Interval(ub - rb, ub + rb).intersect(feasible_mean)
        t_a_ = Interval(time(a.hi), time(a.lo))
        t_b_ = Interval(time(b.hi), time(b.lo))
        lo = log(v - rv) - (log(a.hi) + log(b.hi)) if v - rv > 0 else float("-inf")
        if v + rv <= 0:
            raise ValueError("normalized product moment has no positive values")
        hi = log(v + rv) - (log(a.lo) + log(b.lo))
        bound = max(0.0, min(t_a_.hi, t_b_.hi) - model.tau)
        if hi < model.log_h(0) or lo > model.log_h(bound):
            raise ValueError("shared-time range infeasible")
        c = Interval(model.invert_log_h(lo, tol).lo, model.invert_log_h(hi, tol).hi)
        c = c.intersect(Interval(0, bound))
        l = (t_a_ - c).intersect(Interval(model.tau, model.upper))
        r = (t_b_ - c).intersect(Interval(model.tau, model.upper))
        result["intervals"] = {"shared": c.json(), "left": l.json(), "right": r.json(),
                               "distance": (l + r).json()}
    except ValueError:
        result["intervals"] = None
    return result


def srnj_callback(model, *, delta=0.05, stationary=False, tol=1e-9, rho_bound=None):
    """Adapt a sequence of preprocessed cells to LazyDistanceProvider."""
    def evaluate(cells, a, b):
        result = query(model, cells[a], cells[b], delta, stationary, tol, rho_bound)["point"]
        return result["shared"], result["left"], result["right"]
    return evaluate


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    model = Model(**data["model"])
    cells = {label: preprocess(model, entry["counts"], entry["calibration"], data.get("chromosome_lengths"))
             for label, entry in data["cells"].items()}
    estimates = []
    for a, b in data["pairs"]:
        if a == b:
            raise ValueError("a query needs two distinct cells")
        ans = query(model, cells[a], cells[b], delta=data.get("delta", 0.05),
                    stationary=data.get("stationary", False), rho_bound=data.get("rho_bound"))
        estimates.append({"pair": [a, b], **ans})
    print(json.dumps(estimates, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
