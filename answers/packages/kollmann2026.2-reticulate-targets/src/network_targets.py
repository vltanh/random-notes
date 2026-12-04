"""Cover simple binary level-one subnetworks that can retain both hybrid arcs."""

from functools import cache
from itertools import product

from level_one import Gall, decompose, labels, to_network
from network import Network


def restriction(net, leaves, removed=()):
    """Normalize a partial switching restricted to the specified labels."""
    leaves = set(leaves)
    if not leaves or not leaves <= net.leaves:
        raise ValueError("expected a nonempty subset of leaf labels")
    removed = set(removed)
    pending = list(leaves)
    reached, selected = set(leaves), set()
    while pending:
        child = pending.pop()
        for parent in net.parents[child]:
            arc = parent, child
            if arc in removed:
                continue
            selected.add(arc)
            if parent not in reached:
                reached.add(parent)
                pending.append(parent)
    return Network(net.root, frozenset(selected)).suppress()


def children(spec):
    if isinstance(spec, str):
        return ()
    return spec.blocks if isinstance(spec, Gall) else spec


def nonterminal_port(spec):
    if isinstance(spec, Gall):
        for arm in (spec.left, spec.right):
            if len(arm) >= 2:
                return arm[0], spec.hybrid
    for child in children(spec):
        witness = nonterminal_port(child)
        if witness is not None:
            return witness
    return None


def orchard_obstruction(net):
    """Return an uncovered two-leaf triangle, or None if all subnetworks are covered."""
    witness = nonterminal_port(decompose(net))
    if witness is None:
        return None
    ports = set(min(labels(child)) for child in witness)
    return restriction(net, ports)


def tree_child_obstruction(net):
    """Return a two-label subnetwork uncovered by any minimal tree-child sequence."""
    spec = decompose(net)
    obstruction = orchard_obstruction(net)
    if obstruction is not None:
        return obstruction

    def proper_gall(node):
        if isinstance(node, Gall):
            return node
        for child in children(node):
            below = proper_gall(child)
            if below is not None:
                return below
        return None

    for below in children(spec):
        gall = proper_gall(below)
        if gall is not None:
            x = min(labels(gall.hybrid))
            y = min(labels(spec) - labels(gall))
            leaf_pair = frozenset((x, y))
            return next(net.restrictions(leaf_pair))
    if isinstance(spec, Gall) and spec.left and spec.right:
        return restriction(net, {min(labels(spec.left[0])), min(labels(spec.hybrid))})
    return None


def simplify(net, moves):
    for pair in moves:
        net = net.pick(pair)
    return net


def block_sequences(block):
    if len(block.leaves) == 1 and not block.reticulations:
        yield ()
    else:
        for move in block.pairs:
            for rest in block_sequences(block.pick(move)):
                yield (move,) + rest


def common_covering_sequence(net, target):
    """Construct one minimal sequence preserving a common leaf for the given target.

    The reference must pass orchard_obstruction, and target must be a subnetwork.
    """
    spec = decompose(net)
    if nonterminal_port(spec) is not None:
        raise ValueError("reference has a gall with a nonterminal port")
    if not target.leaves <= net.leaves:
        raise ValueError("target labels must occur in the reference")

    def visit(node, requested):
        if isinstance(node, str):
            return (), node
        rows, representatives = [], []
        for child in children(node):
            subset = requested.leaves & labels(child) if requested is not None else set()
            local = restriction(requested, subset) if subset else None
            moves, representative = visit(child, local)
            rows.extend(moves)
            representatives.append(representative)
        collapsed = simplify(requested, rows) if requested is not None else None
        if isinstance(node, Gall):
            left = len(node.left)
            quotient = Gall(tuple(representatives[:left]), tuple(representatives[left:-1]),
                            representatives[-1])
        else:
            quotient = tuple(representatives)
        block = to_network(quotient)
        for moves in block_sequences(block):
            root, = simplify(block, moves).leaves
            if collapsed is None or simplify(collapsed, moves).leaves == {root}:
                return tuple(rows) + moves, root
        raise ValueError("target is inconsistent with the reference's subnetwork decomposition")

    return visit(spec, target)


@cache
def survival_weight(spec):
    if isinstance(spec, str):
        return 1
    if isinstance(spec, Gall):
        if len(spec.left) + len(spec.right) != 1:
            raise ValueError("child recurrence requires triangular galls")
        side, hybrid = map(survival_weight, spec.blocks)
        return side * hybrid + hybrid
    x, y = map(survival_weight, spec)
    return max(x*y, x+y)


def diamond_cover_size(x, y, z):
    """Minimum for a top diamond with fork-and-triangle children."""
    extra = min(x, y) if z == 1 else int(x == y == 1)
    return x*y*z + z*max(x, y) + extra


def optimal_size(net):
    """Exact orchard value for forks/triangles, optionally below a root diamond."""
    spec = decompose(net)
    weights = [survival_weight(child) for child in children(spec)]
    if isinstance(spec, Gall):
        if len(spec.left) == len(spec.right) == 1:
            return diamond_cover_size(*weights)
        if len(spec.left) + len(spec.right) != 1:
            raise ValueError("unsupported root gall")
    total = 1
    for w in weights:
        total *= w
    return total


def diamond_cells(x, y, z):
    """List optimal (A,B,H,type) rows for abstract child indices."""
    for k in range(z):
        paired = set()
        if z > 1:
            if x < y:
                paired = {(i, (i+k) % y) for i in range(x)}
            elif y > 1:
                paired = {((j+k) % x, j) for j in range(y)}
            elif x > 1:
                paired = {(k % x, 0)}
            elif k > 0:
                paired = {(0, 0)}
        for i, j in product(range(x), range(y)):
            if (i, j) in paired:
                yield i, j, k, "P_A"
                yield i, j, k, "P_B"
            else:
                yield i, j, k, "R"
        assigned_a = {i for i, _ in paired}
        assigned_b = {j for _, j in paired}
        for i in range(x):
            if i not in assigned_a:
                yield i, 0, k, "P_A"
        for j in range(y):
            if j not in assigned_b:
                yield 0, j, k, "P_B"


def _assemble(ports, indices):
    moves, reps = [], []
    for child, index in zip(ports, indices, strict=True):
        row, rep = _survival_row(child, index)
        moves.extend(row)
        reps.append(rep)
    return moves, reps


def _survival_row(node, index):
    if isinstance(node, str):
        return (), node
    ports = children(node)
    first, second = map(survival_weight, ports)
    mixed = first * second
    i, j = divmod(index, second)
    if isinstance(node, Gall):
        if index >= mixed:
            i, j = 0, index - mixed
        moves, (a, h) = _assemble(ports, (i, j))
        moves.append((h, a))
        if index < mixed:
            return moves + [(h, a)], a
        return moves + [(a, h)], h

    if index >= mixed:
        i, j = 0, 0
        left_wins = first == 1
    elif first == 1 or second == 1:
        left_wins = first > 1
    else:
        left_wins = (i+j) % 2 == 0
    moves, (a, b) = _assemble(ports, (i, j))
    if left_wins:
        return moves + [(b, a)], a
    return moves + [(a, b)], b


def optimal_portfolio(net):
    """Stream an optimal ordinary cover on the domain of optimal_size."""
    optimal_size(net)
    spec = decompose(net)
    if isinstance(spec, str):
        yield ()
        return
    ports = children(spec)
    weights = [survival_weight(child) for child in ports]
    if len(ports) == 2:
        for indices in product(*(range(weight) for weight in weights)):
            moves, (a, b) = _assemble(ports, indices)
            moves.append((b, a))
            if isinstance(spec, Gall):
                moves.append((b, a))
            yield tuple(moves)
        return

    for i, j, k, kind in diamond_cells(*weights):
        moves, (a, b, h) = _assemble(ports, (i, j, k))
        block = {
            "R": ((h, a), (h, b), (b, a)),
            "P_A": ((h, a), (b, h), (h, a)),
            "P_B": ((h, b), (a, h), (h, b)),
        }
        yield tuple(moves) + block[kind]
