"""Rooted lineage-specific covarion likelihood with reusable spectral blocks."""

from collections import Counter
from dataclasses import dataclass
from itertools import product
from math import exp, log

import numpy as np
from scipy.linalg import expm


@dataclass(frozen=True)
class Segment:
    time: float
    switching: np.ndarray
    multipliers: np.ndarray


@dataclass(frozen=True)
class Pulse:
    kernel: np.ndarray


@dataclass(frozen=True)
class SharedPulse:
    flag: str
    no: np.ndarray
    yes: np.ndarray


def stochastic(matrix):
    return np.all(matrix >= -1e-13) and np.allclose(matrix.sum(axis=1), 1)


def validate_generator(matrix):
    off_diagonal = matrix - np.diag(np.diag(matrix))
    if not np.all(off_diagonal >= -1e-13) or not np.allclose(matrix.sum(axis=1), 0):
        raise ValueError("Expected a row generator.")


def reversible_basis(generator, base):
    validate_generator(generator)
    if np.any(base <= 0) or not np.isclose(base.sum(), 1):
        raise ValueError("Base frequencies must be a positive probability row.")
    root = np.sqrt(base)
    symmetric = root[:, None] * generator / root[None, :]
    if not np.allclose(symmetric, symmetric.T):
        raise ValueError("The symbol generator must be reversible in the supplied frequencies.")
    eigenvalues, eigenvectors = np.linalg.eigh(symmetric)
    forward = eigenvectors / root[:, None]
    inverse = eigenvectors.T * root[None, :]
    return eigenvalues, forward, inverse


def validate_piece(piece, k):
    if isinstance(piece, Segment):
        if (piece.time < 0 or piece.switching.shape != (k, k)
                or piece.multipliers.shape != (k,) or np.any(piece.multipliers < 0)):
            raise ValueError("Invalid hidden rates, branch duration, or dimensions.")
        validate_generator(piece.switching)
        return
    kernels = (piece.kernel,) if isinstance(piece, Pulse) else (piece.no, piece.yes)
    if any(kern.shape != (k, k) or not stochastic(kern) for kern in kernels):
        raise ValueError("Pulse kernels must be stochastic hidden-state matrices.")


def hidden_kernel(piece, flags):
    if isinstance(piece, Pulse):
        return piece.kernel
    return piece.yes if flags[piece.flag] else piece.no


def blocks_for_piece(piece, eigenvalues, k):
    if isinstance(piece, Segment):
        return np.stack([expm(piece.time * (piece.switching + lam * np.diag(piece.multipliers)))
                         for lam in eigenvalues])
    if isinstance(piece, Pulse):
        return np.broadcast_to(piece.kernel, (len(eigenvalues), k, k))
    return tuple(np.broadcast_to(kern, (len(eigenvalues), k, k))
                 for kern in (piece.no, piece.yes))


def stationary_general(gamma, off_to_on, on_to_off, on_switch, mixing):
    """Wang et al. (2007) general model, with static gamma classes appended."""
    g = len(gamma)
    if off_to_on <= 0 or min(on_to_off, on_switch) < 0 or not 0 <= mixing <= 1:
        raise ValueError("This normalization requires a positive off-to-on rate.")
    gen = np.zeros((3 * g, 3 * g))
    for i in range(g):
        gen[i, g + i] = off_to_on
        gen[g + i, i] = on_to_off
        for j in range(g):
            if i != j:
                gen[g + i, g + j] = on_switch / g
    gen -= np.diag(gen.sum(axis=1))
    on = off_to_on / (off_to_on + on_to_off)
    rates = np.concatenate([np.zeros(g), gamma / on, gamma])
    full = np.repeat([mixing * (1 - on) / g, mixing * on / g, (1 - mixing) / g], g)
    return gen, rates, full


def membership_pulse(k, variable, renewal, turn_on, turn_off, inactive_destination):
    """Structural eligibility pulse preserving the observed character."""
    if not 0 <= turn_on <= 1 or not 0 <= turn_off <= 1:
        raise ValueError("Pulse probabilities must lie in [0, 1].")
    variable = np.asarray(variable, dtype=bool)
    renewal = np.asarray(renewal, dtype=float)
    if (variable.shape != (k,) or renewal.shape != (k,) or variable[inactive_destination]
            or np.any(renewal < 0) or not np.isclose(renewal.sum(), 1)
            or np.any(renewal[~variable] > 0)):
        raise ValueError("Activation must place mass only on covarion-eligible classes.")
    pulse = np.eye(k)
    for i in range(k):
        if variable[i]:
            pulse[i] *= (1 - turn_off)
            pulse[i, inactive_destination] += turn_off
        else:
            pulse[i] *= (1 - turn_on)
            pulse[i] += turn_on * renewal
    return pulse


def reset_for_arrival(source, target, time, intensity):
    """Construct a switch generator with the requested end-of-segment row."""
    if time <= 0 or intensity <= 0:
        raise ValueError("Arrival calibration requires positive time and rate.")
    if any(np.any(x < 0) or not np.isclose(x.sum(), 1) for x in (source, target)):
        raise ValueError("The source and target must be probability rows.")
    stay = np.exp(-time * intensity)
    redraw = -np.expm1(-time * intensity)
    equilibrium = (target - stay * source) / redraw
    if np.any(equilibrium < -1e-13):
        raise ValueError("The specified intensity cannot attain the requested arrival row.")
    equilibrium = np.maximum(equilibrium, 0)
    equilibrium /= equilibrium.sum()
    return intensity * (np.broadcast_to(equilibrium, (len(source), len(source)))
                        - np.eye(len(source)))


def segment_marginal_and_counts(piece, start, symbol_rate=1.0):
    """Track hidden occupation and the expected number of visible substitutions."""
    k = len(start)
    integral_matrix = np.zeros((k + 1, k + 1))
    integral_matrix[:k, :k] = piece.switching
    integral_matrix[:k, k] = piece.multipliers
    value = expm(piece.time * integral_matrix)
    return start @ value[:k, :k], float(start @ value[:k, k]) * symbol_rate


class RootedLikelihood:
    """Likelihoods for a directed rooted tree; edge pieces are in time order."""

    def __init__(self, child_edges, root, base, symbols, start_rates, flag_probs=None):
        self.children = child_edges
        self.root = root
        self.base = np.asarray(base, dtype=float)
        self.start = np.asarray(start_rates, dtype=float)
        if np.any(self.start < 0) or not np.isclose(self.start.sum(), 1):
            raise ValueError("Root rate distribution must be a probability row.")
        self.flags = dict(flag_probs or {})
        if any(not 0 <= prob <= 1 for prob in self.flags.values()):
            raise ValueError("Flag probabilities must lie in [0, 1].")
        self.eval, self.basis, self.inverse = reversible_basis(symbols, self.base)
        self.k = len(self.start)
        self.a = len(self.base)
        self.blocks = {}
        self.edge_flags = {}
        self.counts = {}
        self.eliminate = {}

        def visit(node):
            if node in self.counts:
                raise ValueError("Each tree vertex must be reachable exactly once.")
            self.counts[node] = None
            count = Counter()
            for down, pieces in self.children.get(node, {}).items():
                occurrence = Counter(piece.flag for piece in pieces if isinstance(piece, SharedPulse))
                if any(flag not in self.flags for flag in occurrence):
                    raise ValueError("A shared pulse needs a declared flag probability.")
                count.update(occurrence)
                self.edge_flags[node, down] = set(occurrence)
                for piece in pieces:
                    validate_piece(piece, self.k)
                self.blocks[node, down] = [blocks_for_piece(piece, self.eval, self.k)
                                           for piece in pieces]
                count.update(visit(down))
            self.counts[node] = count
            return count

        self.totals = visit(root)
        self.inside = {node: {flag for flag, value in count.items() if value < self.totals[flag]}
                       for node, count in self.counts.items()}
        for node in self.counts:
            open_groups = set()
            for down in self.children.get(node, {}):
                open_groups.update(self.edge_flags[node, down])
                open_groups.update(self.inside[down])
            self.eliminate[node] = tuple(sorted(open_groups - self.inside[node]))

    def postmultiply(self, node, down, partial, flags):
        pieces = self.children[node][down]
        base = partial @ self.inverse.T
        for piece, block in reversed(list(zip(pieces, self.blocks[node, down]))):
            if isinstance(piece, SharedPulse):
                block = block[flags[piece.flag]]
            base = np.einsum("aij,ja->ia", block, base)
        return base @ self.basis.T

    def site_log_probability(self, observed):
        inside = {node: tuple(sorted(flags)) for node, flags in self.inside.items()}
        table = {}

        def visit(node, known):
            key = (node, tuple(known[flag] for flag in inside[node]))
            if key in table:
                return table[key]
            group = self.eliminate[node]
            accum = np.zeros((self.k, self.a))
            accum_scale = -np.inf
            for values in product((0, 1), repeat=len(group)):
                choices = dict(zip(group, values))
                flags = known | choices
                weights = [self.flags[flag] if value else 1 - self.flags[flag]
                           for flag, value in choices.items()]
                if any(weight == 0 for weight in weights):
                    continue
                term_scale = sum(log(weight) for weight in weights)
                term = np.ones((self.k, self.a))
                if node in observed:
                    symbol = observed[node]
                    if not 0 <= symbol < self.a:
                        raise ValueError("Observed symbols must be alphabet indices.")
                    term[:, np.arange(self.a) != symbol] = 0
                for down in self.children.get(node, {}):
                    child_state, child_scale = visit(down, {flag: flags[flag] for flag in inside[down]})
                    propagated = np.maximum(self.postmultiply(node, down, child_state, flags), 0)
                    term *= propagated
                    maximum = term.max()
                    if maximum == 0:
                        term_scale = -np.inf
                        break
                    term /= maximum
                    term_scale += child_scale + log(maximum)
                if term_scale == -np.inf:
                    continue
                scale = max(accum_scale, term_scale)
                accum = exp(accum_scale - scale) * accum + exp(term_scale - scale) * term
                accum_scale = scale
            peak = accum.max()
            if peak > 0:
                accum /= peak
                accum_scale += log(peak)
            table[key] = (accum, accum_scale)
            return table[key]

        root_partial, log_scale = visit(self.root, {})
        base_mass = float(self.start @ root_partial @ self.base)
        return log_scale + log(base_mass) if base_mass > 0 else -np.inf

    def site(self, observed):
        return exp(self.site_log_probability(observed))
