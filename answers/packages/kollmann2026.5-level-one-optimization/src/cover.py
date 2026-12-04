"""Exact covering numbers and indexed optimal sequences on short-block networks."""

from dataclasses import dataclass
from math import prod

from level_one import Gall, decompose, labels


@dataclass(frozen=True)
class Plan:
    kind: str
    children: tuple
    weight: int
    label: str | None = None

    @property
    def counts(self):
        return tuple(child.weight for child in self.children)

    @property
    def ordinary(self):
        return prod(self.counts)


def block(node):
    if isinstance(node, str):
        return "leaf", ()
    if isinstance(node, Gall):
        left, right = node.left, node.right
        if not left or not right:
            arm = left or right
            if len(arm) == 1:
                return "triangle", arm + (node.hybrid,)
            if len(arm) == 2:
                return "shortcut", arm + (node.hybrid,)
        if len(left) == len(right) == 1:
            return "diamond", left + right + (node.hybrid,)
        return "large gall", node.blocks
    return "fork", node


def plan(node, *, at_root=True):
    """Plan the orchard cover; raises ValueError outside the proved recurrence."""
    kind, parts = block(node)
    if kind == "leaf":
        return Plan(kind, (), 1, node)
    if kind == "large gall":
        raise ValueError("orchard recurrence requires short galls")
    children = tuple(plan(child, at_root=False) for child in parts)
    weights = tuple(child.weight for child in children)
    if kind == "fork":
        x, y = weights
        survival = max(x * y, x + y)
    elif kind == "triangle":
        x, z = weights
        survival = x * z + z
    elif kind == "shortcut":
        x, y, z = weights
        survival = z + max(x * y * z, y * z + x)
    else:
        x, y, z = weights
        survival = max(x * y * z, x + y) + z
        if x * y * z > x + y and not at_root:
            raise ValueError("interior diamond exceeds the survival bound")
    return Plan(kind, children, survival)


def _bad_gall(node, at_root=True):
    kind, parts = block(node)
    if isinstance(node, Gall) and (not at_root or kind == "large gall"):
        return node, at_root
    for child in parts:
        failure = _bad_gall(child, False)
        if failure is not None:
            return failure
    return None


def tree_child_possible(node):
    return _bad_gall(node) is None


def tree_child_obstruction(node):
    """Return a displayed pair or triple that no minimal TCS covers, if one exists."""
    failure = _bad_gall(node)
    if failure is None:
        return None
    gall, is_root = failure
    h = min(labels(gall.hybrid))
    if not is_root:
        outside = min(labels(node) - labels(gall))
        return h, outside
    arm = max(gall.left, gall.right, key=len)
    a = min(labels(arm[0]))
    if gall.left and gall.right:
        return h, a
    b = min(labels(arm[1]))
    return a, (h, b)


def covering_number(network, *, tree_child=False):
    """Read a rooted Network. Return None for infinite tree-child covers."""
    node = decompose(network)
    if tree_child and not tree_child_possible(node):
        return None
    return plan(node).ordinary


def coordinates(index, counts):
    result = []
    for count in reversed(counts):
        index, coordinate = divmod(index, count)
        result.append(coordinate)
    return tuple(reversed(result))


def mixed_choice(k):
    """With x,z >= 2 choose a nonconstant A index over H indices."""
    return int(k == 1)


def survival_row(p, index):
    """Child indices and final-port choice for one row of a survival portfolio."""
    ordinary = p.ordinary
    counts = p.counts
    if p.kind == "diamond":
        return diamond_row(index, counts)
    if index < ordinary:
        chosen = coordinates(index, counts)
        if p.kind == "fork":
            x, y = counts
            i, j = chosen
            if x == 1:
                return chosen, "b"
            if y == 1:
                return chosen, "a"
            return chosen, "a" if (i + j) % 2 == 0 else "b"
        if p.kind == "triangle":
            return chosen, "a"
        x, y, z = counts
        i, j, k = chosen
        if x == 1:
            return chosen, "b"
        if y == 1:
            return chosen, "b" if z > 1 and i == mixed_choice(k) else "a"
        return chosen, "a" if (i + j) % 2 == 0 else "b"

    extra = index - ordinary
    if p.kind == "fork":
        return (0, 0), "a" if counts[0] == 1 else "b"
    if p.kind == "triangle":
        return (0, extra), "h"
    x, y, z = counts
    if extra < z:
        i = mixed_choice(extra) if y == 1 and x >= 2 and z >= 2 else 0
        return (i, 0, extra), "h"
    return (0, 0, 0), "a" if x == 1 else "b"


def diamond_row(index, counts):
    x, y, z = counts
    size = x * y * z
    if index < size:
        i, j, k = coordinates(index, counts)
        if x == y == 1 and z > 1:
            return (i, j, k), "a" if k % 2 == 0 else "b"
        if x == 1:
            choose_a = z > 1 and j == mixed_choice(k)
            return (i, j, k), "a" if choose_a else "b"
        if y == 1:
            choose_b = z > 1 and i == mixed_choice(k)
            return (i, j, k), "b" if choose_b else "a"
        return (i, j, k), "a" if (i + j) % 2 == 0 else "b"
    extra = index - size
    if extra >= z:
        return (0, 0, 0), "a" if x == 1 else "b"
    if x == y == 1 and z > 1:
        return (0, 0, extra), "hb" if extra % 2 == 0 else "ha"
    if x == 1 and z > 1:
        return (0, mixed_choice(extra), extra), "hb"
    if y == 1 and z > 1:
        return (mixed_choice(extra), 0, extra), "ha"
    return (0, 0, extra), "ha"


def local_picks(kind, reps, winner):
    if kind == "fork":
        a, b = reps
        yield (b, a) if winner == "a" else (a, b)
    elif kind == "triangle":
        a, h = reps
        yield h, a
        yield (h, a) if winner == "a" else (a, h)
    elif kind == "shortcut":
        a, b, h = reps
        yield h, b
        yield (a, b) if winner == "b" else (b, a)
        yield {"a": (h, a), "b": (h, b), "h": (a, h)}[winner]
    else:
        a, b, h = reps
        if winner == "ha":
            yield h, b
            yield a, h
            yield b, h
        elif winner == "hb":
            yield h, a
            yield b, h
            yield a, h
        else:
            yield h, a
            yield h, b
            yield (b, a) if winner == "a" else (a, b)


def _emit(p, index, survival, picks):
    if p.kind == "leaf":
        return p.label
    if survival:
        chosen, winner = survival_row(p, index)
    else:
        chosen, winner = coordinates(index, p.counts), "a"
    reps = [_emit(q, i, True, picks) for q, i in zip(p.children, chosen, strict=True)]
    picks.extend(local_picks(p.kind, reps, winner))
    port = {"a": 0, "b": 1}.get(winner, len(reps) - 1)
    return reps[port]


def sequence(p, index, *, survival=False):
    """Return the effective pick pairs and final leaf for a zero-based cover row."""
    limit = p.weight if survival else p.ordinary
    if not 0 <= index < limit:
        raise IndexError("portfolio index out of range")
    result = []
    winner = _emit(p, index, survival, result)
    return result, winner
