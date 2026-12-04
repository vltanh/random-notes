"""Conditional product and sum for one legal top-tree cluster join."""
from collections import defaultdict
from itertools import product


def join(left, right, boundary, state_count):
    """Return a conditional table on the requested parent boundary.

    The children are pairs of a boundary tuple and a table indexed by
    compatible states. The caller supplies a valid top-tree join.
    """
    left_vertices, left_table = left
    right_vertices, right_table = right
    axes = tuple(dict.fromkeys(left_vertices + right_vertices))
    if len({*left_vertices} & {*right_vertices}) != 1 or len(axes) > 3:
        raise ValueError("a cluster join must have one common boundary vertex")
    if len(boundary) > 2 or not set(boundary) <= set(axes):
        raise ValueError("invalid parent boundary")
    positions = {vertex: index for index, vertex in enumerate(axes)}
    left_indices = tuple(positions[vertex] for vertex in left_vertices)
    right_indices = tuple(positions[vertex] for vertex in right_vertices)
    kept = tuple(positions[vertex] for vertex in boundary)

    table = defaultdict(int)
    for assignment in product(range(state_count), repeat=len(axes)):
        left_state = tuple(assignment[i] for i in left_indices)
        right_state = tuple(assignment[i] for i in right_indices)
        parent_state = tuple(assignment[i] for i in kept)
        table[parent_state] += left_table[left_state] * right_table[right_state]
    return boundary, dict(table)
