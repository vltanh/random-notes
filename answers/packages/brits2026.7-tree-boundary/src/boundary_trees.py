"""Exact tree-valued boundary test for a level-one network with listed cycles."""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod

Spectrum = tuple[Q, Q, Q, Q]
Edge = tuple[int, int]
IDENTITY: Spectrum = (Q(1),) * 4


@dataclass(frozen=True)
class Cycle:
    backbone: tuple[int, ...]
    hybrid: int
    inheritance: Q


def edge(a: int, b: int) -> Edge:
    return (a, b) if a < b else (b, a)


def product(a: Spectrum, b: Spectrum) -> Spectrum:
    return tuple(x * y for x, y in zip(a, b))


def squares(a: Spectrum) -> Spectrum:
    return product(a, a)


def stoch_inequality(a: Q, b: Q, c: Q) -> bool:
    """Check sqrt(a) + sqrt(b) <= 1 + sqrt(c) with rational operations."""
    shift = (a + b - 1 - c) / 2
    radicand = a * b
    remainder = c - radicand - shift**2
    bound = 4 * shift**2 * radicand
    if shift >= 0:
        return remainder >= 0 and remainder**2 >= bound
    if radicand <= shift**2 or remainder >= 0:
        return True
    return remainder**2 <= bound


def allowed(channel: Spectrum, model: str, embeddable: bool = False) -> bool:
    """Check a channel represented by rational squares of its eigenvalues."""
    if channel[0] != 1 or any(not 0 < a <= 1 for a in channel[1:]):
        return False
    if model == "JC" and len(set(channel[1:])) != 1:
        return False
    if model == "K2P" and channel[1] != channel[3]:
        return False
    for h, j, k in ((1, 2, 3), (2, 1, 3), (3, 1, 2)):
        if not stoch_inequality(channel[j], channel[k], channel[h]):
            return False
        if embeddable and channel[h] < channel[j] * channel[k]:
            return False
    return True


def positive_case(f: Spectrum, A: Spectrum, B: Spectrum) -> bool:
    """Whether a backbone product with live parent choices has a formal star."""
    if f == IDENTITY:
        return True
    preserved = [h for h in range(1, 4) if f[h] == 1]
    if len(preserved) != 1:
        return False
    j, k = [h for h in range(1, 4) if h != preserved[0]]
    return f[j] == f[k] and A[j] * B[k] == A[k] * B[j]


def connector_squares(f: Spectrum, A: Spectrum, B: Spectrum) -> tuple[Spectrum, ...]:
    m = tuple(A[h] + B[h] * f[h] for h in range(4))
    n = tuple(A[h] * f[h] + B[h] for h in range(4))
    left = tuple(f[h] * m[h] / n[h] for h in range(4))
    right = tuple(f[h] * n[h] / m[h] for h in range(4))
    hybrid = tuple(m[h] * n[h] / f[h] for h in range(4))
    return (left, right, hybrid)


class TreeObstruction(ValueError):
    """A supplied network has no admissible single-tree representation."""


def reduce_boundaries(
    edges: dict[Edge, Spectrum],
    cycles: tuple[Cycle, ...],
    leaves: frozenset[int],
    model: str,
    embeddable: bool = False,
) -> dict[Edge, Spectrum]:
    """Return the exact comparison tree and spectra squared.

    The decomposition lists each simple cycle of a binary level-one input once.
    Vertices are integer IDs, and input edges use ordered endpoint pairs.
    """
    if model not in {"JC", "K2P", "K3P"}:
        raise ValueError("unknown channel model")
    if any(any(x <= 0 for x in value) or not allowed(squares(value), model, embeddable)
           for value in edges.values()):
        raise ValueError("input has an inadmissible transition channel")

    removed = set()
    additions = {}
    aliases = {}
    new_vertex = max(max(pair) for pair in edges) + 1
    for cycle in cycles:
        z = cycle.hybrid
        d = cycle.inheritance
        if not 0 <= d <= 1:
            raise ValueError("inheritance must belong to [0,1]")
        path = cycle.backbone
        u, v = path[0], path[-1]
        left_edge, right_edge = edge(u, z), edge(v, z)
        if d == 0:
            removed.add(left_edge)
            continue
        if d == 1:
            removed.add(right_edge)
            continue
        backbone = tuple(edge(a, b) for a, b in zip(path, path[1:]))
        nonzero = [i for i, pair in enumerate(backbone) if edges[pair] != IDENTITY]
        if len(nonzero) > 1:
            raise TreeObstruction("multiple nonidentity edges on an active backbone")
        A = tuple(d * a for a in edges[left_edge])
        B = tuple((1 - d) * b for b in edges[right_edge])
        removed.update((*backbone, left_edge, right_edge))
        if not nonzero:
            aliases.update((node, u) for node in path)
            additions[edge(u, z)] = squares(tuple(a + b for a, b in zip(A, B)))
            continue
        index, = nonzero
        f = edges[backbone[index]]
        if not positive_case(f, A, B):
            raise TreeObstruction("active trinet fails formal star criterion")
        aliases.update((node, u) for node in path[:index + 1])
        aliases.update((node, v) for node in path[index + 1:])
        for port, coefficient in zip((u, v, z), connector_squares(f, A, B)):
            additions[edge(port, new_vertex)] = coefficient
        new_vertex += 1

    tree = {
        edge(aliases.get(a, a), aliases.get(b, b)): squares(value)
        for (a, b), value in edges.items()
        if (a, b) not in removed
    }
    tree.update(additions)
    adjacency = {}
    for a, b in tree:
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)

    for vertex in tuple(adjacency):
        neighbors = adjacency[vertex]
        if vertex in leaves or len(neighbors) != 2:
            continue
        a, b = neighbors
        tree[edge(a, b)] = product(tree.pop(edge(a, vertex)), tree.pop(edge(b, vertex)))
        adjacency[a].remove(vertex)
        adjacency[b].remove(vertex)
        adjacency[a].add(b)
        adjacency[b].add(a)
        del adjacency[vertex]

    for pair, value in tree.items():
        if not allowed(value, model, embeddable):
            raise TreeObstruction(f"effective transition on {pair} is inadmissible")
    return tree


def split_spectra(tree: dict[Edge, Spectrum], leaves: frozenset[int]) -> dict:
    """Report positive split spectra using the side excluding the first leaf."""
    root = min(leaves)
    adjacency = {}
    for a, b in tree:
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)
    visit = [(root, None)]
    for vertex, parent in visit:
        visit.extend((neighbor, vertex) for neighbor in adjacency[vertex] if neighbor != parent)
    below = {}
    result = {}
    for vertex, parent in reversed(visit):
        side = below.setdefault(vertex, set())
        if vertex in leaves:
            side.add(vertex)
        if parent is not None:
            channel = tree[edge(vertex, parent)]
            if channel != IDENTITY:
                result[frozenset(side)] = channel
            below.setdefault(parent, set()).update(side)
    return result
