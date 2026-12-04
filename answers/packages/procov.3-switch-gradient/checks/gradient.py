"""Blockwise likelihood gradients for edge-heterogeneous covarion mixtures."""

from dataclasses import dataclass
from math import log

import numpy as np
from scipy.linalg import expm, expm_frechet
from scipy.special import logsumexp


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


@dataclass(frozen=True)
class Edge:
    time: float
    switching: np.ndarray
    multipliers: np.ndarray


@dataclass(frozen=True)
class Category:
    root_hidden: np.ndarray
    edges: dict


@dataclass(frozen=True)
class EdgeGradient:
    time: float
    switching: np.ndarray
    multipliers: np.ndarray

    def switch_rate(self, tail, head):
        return self.switching[tail, head] - self.switching[tail, tail]


@dataclass(frozen=True)
class Score:
    likelihood: float
    logits: np.ndarray
    edges: tuple


def normalize(partial):
    scale = partial.max()
    if scale <= 0:
        return partial, -np.inf
    return partial / scale, log(scale)


class MixtureLikelihood:
    def __init__(self, root, children, symbols, stationary, categories, logits):
        self.root = root
        self.children = children
        self.categories = tuple(categories)
        self.stationary = np.asarray(stationary, dtype=float)
        self.eigenvalues, self.basis, self.inverse = reversible_basis(symbols, self.stationary)
        self.a = len(stationary)
        self.edges = tuple((parent, child) for parent, next_nodes in children.items() for child in next_nodes)
        self.order = []
        todo = [root]
        visited = set()
        while todo:
            vertex = todo.pop()
            if vertex in visited:
                raise ValueError("The rooted tree must contain each vertex once.")
            visited.add(vertex)
            self.order.append(vertex)
            todo.extend(reversed(children.get(vertex, ())))
        if any(parent not in visited for parent, _ in self.edges):
            raise ValueError("The rooted tree has disconnected edges.")
        logits = np.asarray(logits, dtype=float)
        if logits.shape != (len(self.categories),) or not len(logits) or not np.isfinite(logits).all():
            raise ValueError("Specify one finite mixture logit per category.")
        self.log_weights = logits - logsumexp(logits)
        self.weights = np.exp(self.log_weights)
        self.blocks = []
        self.transitions = []
        self.root_rows = []
        for category in self.categories:
            root_hidden = np.asarray(category.root_hidden, dtype=float)
            k = len(root_hidden)
            if np.any(root_hidden < 0) or not np.isclose(root_hidden.sum(), 1) or set(category.edges) != set(self.edges):
                raise ValueError("Invalid hidden root row or incomplete category edges.")
            self.root_rows.append(root_hidden[:, None] * self.stationary[None, :])
            blocks = {}
            transitions = {}
            for edge, entry in category.edges.items():
                if (entry.time < 0 or entry.switching.shape != (k, k)
                        or entry.multipliers.shape != (k,) or np.any(entry.multipliers < 0)):
                    raise ValueError("Invalid edge dimensions, duration or multipliers.")
                validate_generator(entry.switching)
                diag = np.diag(entry.multipliers)
                blocks[edge] = np.stack([entry.time * (entry.switching + lam * diag)
                                         for lam in self.eigenvalues])
                transitions[edge] = np.stack([expm(matrix) for matrix in blocks[edge]])
            self.blocks.append(blocks)
            self.transitions.append(transitions)

    def up_edge(self, transition, child):
        transformed = child @ self.inverse.T
        output = np.einsum("aij,ja->ia", transition, transformed) @ self.basis.T
        return np.maximum(output, 0)

    def down_edge(self, transition, parent):
        transformed = parent @ self.basis
        output = np.einsum("ia,aij->ja", transformed, transition) @ self.inverse
        return np.maximum(output, 0)

    def evidence(self, k, observed):
        if observed is None:
            return np.ones((k, self.a))
        row = np.zeros((k, self.a))
        row[:, observed] = 1
        return row

    def upward(self, z, pattern):
        k = len(self.root_rows[z])
        inside, carried, logs, evidence = {}, {}, {}, {}
        transitions = self.transitions[z]
        for vertex in reversed(self.order):
            shape = self.evidence(k, pattern.get(vertex))
            scaled = shape.copy()
            log_scale = 0.0
            for child in self.children.get(vertex, ()):
                edge = vertex, child
                message = self.up_edge(transitions[edge], inside[child])
                carried[edge] = message
                scaled, extra = normalize(scaled * message)
                log_scale += logs[child] + extra
            inside[vertex], evidence[vertex], logs[vertex] = scaled, shape, log_scale
        terminal = float(np.sum(inside[self.root] * self.root_rows[z]))
        value = logs[self.root] + log(terminal) if terminal > 0 else -np.inf
        return value, inside, carried, evidence

    def accumulate(self, z, upward, weight, cache):
        _, inside, carried, evidence = upward
        outside = {self.root: self.root_rows[z]}
        transitions = self.transitions[z]
        for vertex in self.order:
            children = self.children.get(vertex, ())
            if not children:
                continue
            mask = evidence[vertex]
            suffix = [None] * len(children)
            suffix_product = np.ones_like(mask)
            for index in reversed(range(len(children))):
                suffix[index] = suffix_product
                suffix_product, _ = normalize(suffix_product * carried[vertex, children[index]])
            prefix, _ = normalize(outside[vertex] * mask)
            for index, child in enumerate(children):
                edge = vertex, child
                before, _ = normalize(prefix * suffix[index])
                denominator = np.sum(before * carried[edge])
                if not denominator > 0:
                    raise ArithmeticError("A positive site likelihood gave a zero edge denominator.")
                u = before @ self.basis
                v = inside[child] @ self.inverse.T
                cache[edge] += (weight / denominator) * np.einsum("ia,ja->aij", u, v)
                outside[child], _ = normalize(self.down_edge(transitions[edge], before))
                prefix, _ = normalize(prefix * carried[edge])

    def edge_gradient(self, z, edge, statistic):
        entry = self.categories[z].edges[edge]
        adjoints = np.stack([expm_frechet(block.T, gradient, compute_expm=False)
                             for block, gradient in zip(self.blocks[z][edge], statistic)])
        hidden = entry.time * adjoints.sum(axis=0)
        multiplier = entry.time * np.einsum("a,aii->i", self.eigenvalues, adjoints)
        diag = np.diag(entry.multipliers)
        time = sum(float(np.sum(adj * (entry.switching + lam * diag)))
                   for adj, lam in zip(adjoints, self.eigenvalues))
        return EdgeGradient(time, hidden, multiplier)

    def scores(self, patterns, derivatives=True):
        total = 0.0
        logit_grad = np.zeros_like(self.log_weights)
        stats = [{edge: np.zeros_like(block) for edge, block in cache.items()} for cache in self.blocks]
        for pattern, count in patterns:
            if count < 0:
                raise ValueError("Pattern frequencies must be nonnegative.")
            if not count:
                continue
            upward = [self.upward(z, pattern) for z in range(len(self.categories))]
            joint = self.log_weights + [entry[0] for entry in upward]
            value = logsumexp(joint)
            if not np.isfinite(value):
                raise ArithmeticError("An observed pattern has zero likelihood in the mixture.")
            total += count * value
            if derivatives:
                responsibilities = np.exp(joint - value)
                logit_grad += count * (responsibilities - self.weights)
                for z, responsibility in enumerate(responsibilities):
                    if responsibility > 0:
                        self.accumulate(z, upward[z], count * responsibility, stats[z])
        edges = tuple({edge: self.edge_gradient(z, edge, statistic)
                       for edge, statistic in cache.items()}
                      for z, cache in enumerate(stats)) if derivatives else ()
        return Score(total, logit_grad, edges)
