"""A two-clade fixed-tree likelihood fixture using exact rational arithmetic."""
from fractions import Fraction
from itertools import product

from budget import optimize, projection_trace, replay


TRANSITION = ((Fraction(7, 8), Fraction(1, 8)), (Fraction(1, 4), Fraction(3, 4)))


def child_message(values):
    return tuple(sum(a * b for a, b in zip(row, values, strict=True)) for row in TRANSITION)


def merge(left, right):
    return tuple(a * b for a, b in zip(child_message(left), child_message(right), strict=True))


def clade_value(states):
    if len(states) == 1:
        observation = states[0]
        if observation is None:
            return 1, 1
        return int(observation == 0), int(observation == 1)
    middle = len(states) // 2
    return merge(clade_value(states[:middle]), clade_value(states[middle:]))


def likelihood(left, right):
    a, b = merge(left, right)
    return a * Fraction(2, 3) + b * Fraction(1, 3)


def abstract_patterns(width):
    """Binary orthogonal-code patterns, interpreted only as abstract tip data."""
    if width < 2 or width & (width - 1):
        raise ValueError("pattern width must be a power of two")
    return [tuple((a & x).bit_count() % 2 for x in range(width)) for a in range(width)]


def compare_grid(width, capacity):
    patterns = abstract_patterns(width)
    columns = [a + b for a, b in product(patterns, repeat=2)]
    projections = (range(width), range(width, 2 * width))
    sites = list(projection_trace(columns, projections))
    requests = [event for site in sites for event in site]
    costs = {0: 2 * width - 1, 1: 2 * width - 1}
    selected = optimize(requests, costs, capacity)
    misses = 0

    def compute(_, states):
        nonlocal misses
        misses += 1
        return clade_value(states)

    scores = list(replay(sites, selected, compute, lambda tables: likelihood(tables[0], tables[1])))
    return columns, scores, misses, requests, selected
