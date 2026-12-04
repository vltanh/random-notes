"""Exhaustive reference using individual graph reductions."""

from functools import cache

def syntactic_cps(sequence):
    return all(y == sequence[-1][1] or any(y == z for z, _ in sequence[i + 1:])
               for i, (_, y) in enumerate(sequence))


@cache
def min_reductions(net):
    """All effective complete sequences of a small network."""
    if len(net.leaves) == 1 and not net.reticulations:
        return ((),)
    return tuple((pick,) + suffix for pick in net.pairs
                 for suffix in min_reductions(net.pick(pick)))


def apply(net, sequence):
    for pick in sequence:
        net = net.pick(pick)
    return net
