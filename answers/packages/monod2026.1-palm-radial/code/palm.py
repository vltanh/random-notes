"""Exact radial tropical tree laws in a floating-point reference sampler."""
from itertools import combinations
import math
import random


def logcomb(n, k):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def logsumexp(weights):
    center = max(weights)
    return center + math.log(sum(math.exp(w - center) for w in weights))


def choose(weights, rng):
    center = max(weights)
    return rng.choices(range(len(weights)), weights=[math.exp(x - center) for x in weights])[0]


def gauge(x):
    top = max(x)
    return tuple(value - top for value in x)


def tropical_distance(x, y):
    delta = [u - v for u, v in zip(x, y, strict=True)]
    return max(delta) - min(delta)


def checked_center(center, n):
    if len(center) != math.comb(n, 2) or any(not math.isfinite(x) for x in center):
        raise ValueError("center must have one finite coordinate per leaf pair")
    return tuple(center)


def core_and_tail_logs(dim, a, sigma, power):
    """Unnormalized masses relative to the common angular surface weight."""
    result = []
    if a > 0:
        result.append((None, dim * math.log(a) - math.log(dim)))
    for k in range(dim):
        exponent = dim - 1 - k
        if exponent and a == 0:
            continue
        shape = (k + 1) / power
        mass = (logcomb(dim - 1, k) + (exponent * math.log(a) if exponent else 0)
                + (k + 1) * math.log(sigma) + math.lgamma(shape) - math.log(power))
        result.append((shape, mass))
    return result


class RadialSampler:
    """Shared radial and rejection steps for a homogeneous tree space."""

    def __init__(self, dim, sigma=1.0, power=2.0, seed=None):
        if (dim < 1 or not math.isfinite(sigma) or sigma <= 0
                or not math.isfinite(power) or power <= 0):
            raise ValueError("positive dimension, scale and power required")
        self.dim, self.sigma, self.power = dim, sigma, power
        self.rng = random.Random(seed)

    def radial_shape(self, radius):
        raise NotImplementedError

    def sample(self, center=None, max_attempts=None):
        if center is None:
            center = (0.0,) * math.comb(self.n, 2)
        center = checked_center(center, self.n)
        a = max(center) - min(center)
        mixture = core_and_tail_logs(self.dim, a, self.sigma, self.power)
        logs = [log_mass for _, log_mass in mixture]
        attempts = 0
        while max_attempts is None or attempts < max_attempts:
            attempts += 1
            shape, _ = mixture[choose(logs, self.rng)]
            if shape is None:
                radius = a * self.rng.random() ** (1 / self.dim)
            else:
                radius = a + self.sigma * self.rng.gammavariate(shape, 1.0) ** (1 / self.power)
            x = self.radial_shape(radius)
            if a == 0:
                return x, attempts
            distance = tropical_distance(x, center)
            log_ratio = (max(radius - a, 0) / self.sigma) ** self.power
            log_ratio -= (distance / self.sigma) ** self.power
            if math.log1p(-self.rng.random()) <= min(log_ratio, 0.0):
                return x, attempts
        raise RuntimeError("rejection budget exhausted")


class RootedSampler(RadialSampler):
    """Rooted ultrametrics with either gap or quotient Euclidean reference measure."""

    def __init__(self, n, sigma=1.0, power=2.0, measure="gap", seed=None):
        if n < 3 or measure not in {"gap", "euclidean"}:
            raise ValueError("expected at least three leaves and a known reference measure")
        super().__init__(n - 2, sigma, power, seed)
        self.n, self.measure = n, measure
        self.pairs = tuple(combinations(range(n), 2))
        self.history_masses = [0.0] * (n + 1)
        self.split_logs = {}
        if measure == "euclidean":
            for m in range(2, n + 1):
                weights = [logcomb(m, a) + logcomb(m - 2, a - 1)
                           + self.history_masses[a] + self.history_masses[m - a]
                           for a in range(1, m)]
                self.split_logs[m] = weights
                self.history_masses[m] = 0.5 * math.log(m) - math.log(2) + logsumexp(weights)
            self.log_cone_mass = self.history_masses[n] - 0.5 * math.log(n * math.comb(n, 2))
        else:
            self.log_cone_mass = sum(math.log(math.comb(m, 2)) for m in range(2, n + 1))

    def log_star_normalizer(self):
        shape = self.dim / self.power
        return (self.log_cone_mass + self.dim * math.log(self.sigma) + math.lgamma(shape)
                - math.log(self.power) - math.lgamma(self.dim))

    def _weighted_history(self, leaves):
        if len(leaves) < 2:
            return []
        a = choose(self.split_logs[len(leaves)], self.rng) + 1
        left = tuple(sorted(self.rng.sample(leaves, a)))
        in_left = set(left)
        right = tuple(x for x in leaves if x not in in_left)
        histories = [self._weighted_history(left), self._weighted_history(right)]
        slots = set(self.rng.sample(range(len(leaves) - 2), len(histories[0])))
        sides = list(map(iter, histories))
        return [next(sides[0 if i in slots else 1]) for i in range(len(leaves) - 2)] + [(left, right)]

    def history(self):
        if self.measure == "euclidean":
            return self._weighted_history(tuple(range(self.n)))
        pending, result = [(i,) for i in range(self.n)], []
        while len(pending) > 1:
            a, b = sorted(self.rng.sample(range(len(pending)), 2), reverse=True)
            left, right = pending.pop(a), pending.pop(b)
            pending.append(tuple(sorted((*left, *right))))
            result.append((left, right))
        return result

    def radial_shape(self, radius):
        gap_weights = [self.rng.expovariate(1) for _ in range(self.dim)]
        total = sum(gap_weights)
        times, level = [], -radius
        for g in gap_weights:
            times.append(level)
            level += radius * g / total
        times.append(0.0)
        d = {}
        for t, (left, right) in zip(times, self.history(), strict=True):
            for a in left:
                for b in right:
                    d[min(a, b), max(a, b)] = t
        return tuple(d[p] for p in self.pairs)

    def sample(self, center=None, max_attempts=None):
        if center is not None:
            center = checked_center(center, self.n)
            d = dict(zip(self.pairs, center, strict=True))
            for i, j, k in combinations(range(self.n), 3):
                times = sorted((d[i, j], d[i, k], d[j, k]))
                if times[-2] != times[-1]:
                    raise ValueError("center must be an ultrametric")
        return super().sample(center, max_attempts)
