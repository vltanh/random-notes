"""Compile signed affine indel histories on a fixed alignment into event sets."""

from fractions import Fraction
from itertools import product

from solve import Instance


def affine_instance(edges, fixed_rows, vertices, columns, opening, extension):
    """Rows contain 0 for absence, 1 for presence and None for unknown."""
    events = []
    obligations = []
    rules = []
    occupancy = {}
    templates = {}
    for vertex in vertices:
        for column in range(columns):
            fixed = fixed_rows.get(vertex, (None,) * columns)[column]
            candidates = []
            for state in (range(2) if fixed is None else (fixed,)):
                if state not in (0, 1):
                    raise ValueError("Occupancy states must be 0, 1, or None.")
                name = f"row:{vertex}:{column}:{state}"
                events.append((column, name, Fraction(0)))
                occupancy[vertex, column, state] = name
                candidates.append(name)
            obligations.append((True, candidates))
    for parent, child in edges:
        start_or_end = {}
        covering = [[] for _ in range(columns)]
        for left in range(columns):
            for state_a, state_b in product(range(2), repeat=2):
                equal = state_a == state_b
                ends = (left + 1,) if equal else range(left + 1, columns + 1)
                for right in ends:
                    prerequisite = []
                    for column in range(left, right):
                        for v, val in ((parent, state_a), (child, state_b)):
                            key = (v, column, val)
                            prerequisite.append(occupancy.get(key))
                    if None in prerequisite:
                        continue
                    name = f"edge:{parent}:{child}:{left}:{right}:{state_a}{state_b}"
                    cost = Fraction(0) if equal else opening + (right - left - 1) * extension
                    events.append((left, name, cost))
                    templates[name] = (parent, child, left, right, state_a, state_b)
                    for l in range(left, right):
                        covering[l].append(name)
                    rules.extend((name, needed, 1, 0) for needed in prerequisite)
                    if not equal:
                        start_or_end.setdefault((left, state_a, state_b), ([], []))[0].append(name)
                        start_or_end.setdefault((right, state_a, state_b), ([], []))[1].append(name)
        obligations.extend((True, alternatives) for alternatives in covering)
        for starts, finishes in start_or_end.values():
            rules.extend((left, right, 1, 1) for left in finishes for right in starts)
    ordered = sorted(events)
    names = tuple(name for _, name, _ in ordered)
    ids = {name: index for index, name in enumerate(names)}
    instance = Instance(
        names,
        tuple(cost for _, _, cost in ordered),
        tuple((kind, frozenset(ids[name] for name in terms)) for kind, terms in obligations),
        tuple((ids[left], ids[right], a, b) for left, right, a, b in rules),
        (),
    )
    return instance, occupancy, templates
