"""Exhaustive finite checks on retained-cycle targets and diamond cover values."""

from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from level_one import Gall, decompose, to_network
from network_targets import (common_covering_sequence, diamond_cells, diamond_cover_size,
                             optimal_portfolio, optimal_size, orchard_obstruction, restriction,
                             tree_child_obstruction)
from oracle import apply, min_reductions, syntactic_cps


def shape_key(node):
    if isinstance(node, str):
        return ("leaf", node)
    if isinstance(node, Gall):
        arms = tuple(sorted(tuple(map(shape_key, arm)) for arm in (node.left, node.right)))
        return ("gall", arms, shape_key(node.hybrid))
    return ("fork", tuple(sorted(map(shape_key, node))))


def key(net):
    return shape_key(decompose(net))


def targets(net):
    choices = [tuple([None] + [(p, h) for p in net.parents[h]]) for h in net.reticulations]
    known = {}
    for retained_count in range(1, len(net.leaves) + 1):
        for subset in combinations(sorted(net.leaves), retained_count):
            for variant in product(*choices):
                target = restriction(net, subset, (arc for arc in variant if arc is not None))
                target.check_tree_child()
                known[key(target)] = target
    return known


def is_tcs(moves):
    first = set()
    for x, y in moves:
        if y in first:
            return False
        first.add(x)
    return True


def optimum(masks, goal):
    choices = [[] for _ in range(goal.bit_length())]
    maximal = []
    for mask in sorted(set(masks), key=int.bit_count, reverse=True):
        if not mask or any(mask & bigger == mask for bigger in maximal):
            continue
        maximal.append(mask)
        for i in range(mask.bit_length()):
            if mask & (1 << i):
                choices[i].append(mask)
    if any(not rows for rows in choices):
        return None

    @cache
    def visit(left):
        if not left:
            return 0
        pivot = min((i for i in range(left.bit_length()) if left & (1 << i)),
                    key=lambda i: len(choices[i]))
        return 1 + min(visit(left & ~row) for row in choices[pivot])

    return visit(goal)


def compare(spec):
    net = to_network(spec)
    known = targets(net)
    orchard = orchard_obstruction(net)
    constrained = tree_child_obstruction(net)
    if orchard is not None:
        assert len(orchard.leaves) == 2 and len(orchard.reticulations) == 1
    if constrained is not None:
        assert len(constrained.leaves) == 2

    enumeration = len(net.leaves) <= 6
    candidate_rows = min_reductions(net) if enumeration else ()
    tcs_rows = [row for row in candidate_rows if is_tcs(row)]
    for witness, rows in ((orchard, candidate_rows), (constrained, tcs_rows)):
        if witness is not None:
            assert key(witness) in known
            assert all(len(apply(witness, moves).leaves) > 1 for moves in rows)

    if orchard is None:
        for target in known.values():
            moves, winner = common_covering_sequence(net, target)
            assert syntactic_cps(moves)
            assert len(moves) == len(net.leaves) + len(net.reticulations) - 1
            current = net
            for pair in moves:
                reduced = current.pick(pair)
                assert reduced != current
                current = reduced
            assert apply(target, moves).leaves == current.leaves == {winner}

    exact_values = 0
    if enumeration:
        target_list = tuple(known.values())
        goal = (1 << len(target_list)) - 1
        masks, tcs_masks = [], []
        for moves in candidate_rows:
            mask = sum(1 << i for i, target in enumerate(target_list)
                       if len(apply(target, moves).leaves) == 1)
            masks.append(mask)
            if is_tcs(moves):
                tcs_masks.append(mask)
        real = optimum(masks, goal)
        assert (real is None) == (orchard is not None)
        real_tcs = optimum(tcs_masks, goal)
        assert (real_tcs is None) == (constrained is not None)
        if real_tcs is not None:
            assert real == real_tcs
        try:
            wanted = optimal_size(net)
        except ValueError:
            pass
        else:
            assert wanted == real
            generated = tuple(optimal_portfolio(net))
            assert len(set(generated)) == len(generated) == wanted
            assert all(moves in candidate_rows for moves in generated)
            assert all(any(len(apply(target, moves).leaves) == 1 for moves in generated)
                       for target in target_list)
            if real_tcs is not None:
                assert all(is_tcs(moves) for moves in generated)
            exact_values += 1
        min_reductions.cache_clear()
    return len(known), int(orchard is not None), int(constrained is not None), exact_values


def grid_requirements(x, y, z):
    return ({(i, j, k, mode) for i, j, k in product(range(x), range(y), range(z))
             for mode in ("A", "B")}
            | {(i, j, -1, "AB") for i, j in product(range(x), range(y))}
            | {(i, -1, k, "AH") for i, k in product(range(x), range(z))}
            | {(-1, j, k, "BH") for j, k in product(range(y), range(z))})


def grid_covers(row):
    i, j, k, kind = row
    if kind == "R":
        return {(i, j, k, "A"), (i, j, k, "B"), (i, j, -1, "AB")}
    if kind == "P_A":
        return {(i, j, k, "B"), (i, -1, k, "AH")}
    return {(i, j, k, "A"), (-1, j, k, "BH")}


def check_grids():
    count, exact = 0, 0
    for x, y, z in product(range(1, 9), repeat=3):
        requests = grid_requirements(x, y, z)
        rows = tuple(diamond_cells(x, y, z))
        assert len(rows) == len(set(rows)) == diamond_cover_size(x, y, z)
        assert frozenset().union(*(grid_covers(row) for row in rows)) == requests
        count += 1
        if max(x, y, z) <= 2:
            mapping = {req: 1 << i for i, req in enumerate(requests)}
            masks = [sum(mapping[req] for req in grid_covers(row))
                     for row in product(range(x), range(y), range(z), ("R", "P_A", "P_B"))]
            assert len(rows) == optimum(masks, (1 << len(requests)) - 1)
            exact += 1
    return count, exact


def comb(stem, size):
    if size == 1:
        return stem + "0"
    return stem + str(size - 1), comb(stem, size - 1)


if __name__ == "__main__":
    examples = [comb("x", k) for k in range(1, 7)]
    for p, q in product(range(4), repeat=2):
        if 0 < p + q <= 5:
            left = tuple(f"a{i}" for i in range(p))
            right = tuple(f"b{i}" for i in range(q))
            examples.append(Gall(left, right, "h"))
    triangle = Gall(("j",), (), "k")
    diamond = Gall(("d",), ("e",), "f")
    bad = Gall(("g",), ("i", "m"), "n")
    examples += [(triangle, diamond), (triangle, "z"), (bad, diamond),
                 Gall((triangle,), (diamond,), "x"), Gall((), (triangle,), "a"),
                 Gall((), ("a",), triangle), Gall((triangle,), ("a",), "b"),
                 Gall(("a",), ("b",), triangle), Gall(("a",), (triangle,), "b"),
                 Gall((diamond,), (), triangle), Gall((bad,), (), triangle)]
    for x, y, z in product(range(1, 4), repeat=3):
        if x+y+z <= 6:
            examples.append(Gall((comb("x", x),), (comb("y", y),), comb("z", z)))
    tally = [compare(spec) for spec in {repr(spec): spec for spec in examples}.values()]
    targets_seen, orchard_bad, tcs_bad, exact = map(sum, zip(*tally))
    counts, exact_grids = check_grids()
    print(f"Checked {targets_seen} distinct subnetworks of {len(tally)} references, "
          f"including {orchard_bad} orchard and {tcs_bad} tree-child obstructions.")
    print(f"Verified {exact} graph optima, {counts} diamond schedules and "
          f"{exact_grids} independent abstract grid optima.")
