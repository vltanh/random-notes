"""Exact local quartet profiles from a laminar family of unrooted splits."""

from collections import Counter
from math import prod

QUARTETS = ("AB|CD", "AC|BD", "AD|BC")
PAIRING = {3: 0, 12: 0, 5: 1, 10: 1, 9: 2, 6: 2}


def bits(mask):
    while mask:
        leaf = mask & -mask
        yield leaf
        mask ^= leaf


def canonical(side, present):
    return min(side, present ^ side)


def nontrivial(side, present):
    return min(side.bit_count(), (present ^ side).bit_count()) >= 2


def incompatible(a, b, present):
    return all((a & b, a & (present ^ b), (present ^ a) & b, (present ^ a) & (present ^ b)))


def incident_groups(axes, center, present):
    """Take the two maximal proper reference sides within either center side."""
    groups = []
    for side in (center, present ^ center):
        candidates = {part for edge in axes for part in (edge, present ^ edge)
                      if 0 < part < side and part & side == part}
        remaining = side
        subgroups = []
        for part in sorted(candidates, key=lambda s: (-s.bit_count(), s)):
            if part & remaining == part:
                subgroups.append(part)
                remaining ^= part
        if len(subgroups) != 2 or remaining:
            raise ValueError("the selected axis must have two adjacent branches at each end")
        groups.extend(sorted(subgroups, key=lambda s: s & -s))
    return tuple(groups)


def skeleton(present, splits, groups):
    """Orient the retained splits away from one leaf and find immediate parents."""
    root_leaf = present & -present
    sides = {present ^ s if s & root_leaf else s for s in splits}
    if any(not 0 < side < present or side & present != side for side in sides):
        raise ValueError("split lies outside the observed taxon mask")

    children = [[]]
    parent_of_leaf = {leaf: 0 for leaf in bits(present)}
    for side in sorted(sides, key=lambda s: (-s.bit_count(), s)):
        owners = {parent_of_leaf[leaf] for leaf in bits(side)}
        if len(owners) != 1:
            raise ValueError("split family is not laminar")
        parent = owners.pop()
        i = len(children)
        children[parent].append(i)
        children.append([])
        for leaf in bits(side):
            parent_of_leaf[leaf] = i
    multiplicity = [[0] * len(groups) for _ in children]
    for color, group in enumerate(groups):
        for leaf in bits(present & group):
            multiplicity[parent_of_leaf[leaf]][color] += 1
    return children, multiplicity


def direct_choices(multiplicity):
    """Choose at most one direct leaf from each color."""
    choices = {(0, ()): 1}
    for i, number in enumerate(multiplicity):
        if number:
            extension = {(mask | (1 << i), forest + (i,)): n * number
                         for (mask, forest), n in choices.items()}
            choices.update(extension)
    return choices


def shape_states(children, multiplicity):
    states = [None] * len(children)
    for u in range(len(children) - 1, -1, -1):
        forests = direct_choices(multiplicity[u])
        for child in children[u]:
            updated = Counter()
            for (left_colors, left), a in forests.items():
                for (right_colors, right), b in states[child].items():
                    if left_colors & right_colors:
                        continue
                    new = left + (right,) if right_colors else left
                    updated[left_colors | right_colors, new] += a * b
            forests = updated
        choices = Counter()
        for (colors, forest), count in forests.items():
            shape = forest[0] if len(forest) == 1 else forest
            choices[colors, shape] += count
        states[u] = choices
    return states[0]


def pair_masks(shape):
    if isinstance(shape, int):
        return 1 << shape, set()
    color_mask = 0
    splits = set()
    for child in shape:
        child_mask, other = pair_masks(child)
        color_mask |= child_mask
        splits.update(other)
    if color_mask.bit_count() == 2:
        splits.add(color_mask)
    return color_mask, splits


def quartet_counts(present, splits, groups):
    """Counts for AB|CD, AC|BD, AD|BC, and unresolved."""
    counts = [0, 0, 0, 0]
    if not all(present & group for group in groups):
        return tuple(counts)
    children, multiplicity = skeleton(present, splits, groups)
    for (colors, shape), count in shape_states(children, multiplicity).items():
        if colors != 15:
            continue
        _, pairs = pair_masks(shape)
        quartet = PAIRING[next(iter(pairs))] if pairs else 3
        counts[quartet] += count
    return tuple(counts)


def split_profile(present, projected, absent, unmapped, groups):
    """Return local whole-split and quartet diagnostics for one decisive locus."""
    total = prod((present & group).bit_count() for group in groups)
    if not total:
        return None
    a, b, c, d = (group & present for group in groups)
    local = tuple(canonical(side, present) for side in (a | b, a | c, a | d))
    actual = (projected - absent) | unmapped
    whole = tuple(int(side in actual) for side in local)
    _, alt1, alt2, _ = quartet_counts(present, unmapped, groups)
    if len(actual) == present.bit_count() - 3:
        quartet = total - alt1 - alt2, alt1, alt2, 0
    else:
        quartet = quartet_counts(present, actual, groups)
    return whole, quartet
