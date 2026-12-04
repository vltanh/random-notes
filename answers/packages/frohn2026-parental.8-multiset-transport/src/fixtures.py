"""Small network examples with exact multiplicity gaps."""

from weighted_pps import Network, Problem


def weighted_diamond(high):
    # r -> p,q; both p,q -> h; two zero side leaves; h -> u -> leaves 0,1.
    arcs = ((0,1),(0,2),(1,3),(2,3),(1,4),(2,5),(3,6),(6,7),(6,8))
    net = Network(tuple(range(9)), arcs, 0)
    observations = {4: 0, 5: 0, 7: 0, 8: 1}
    return Problem(net, (0, 1), observations, {},
                   lambda e, a, b: int(a != b) * (1 if e == 6 else high))


def star_metric_diamond():
    # Each lower branch contains two mixed cherries. The pairs of colors differ.
    arcs = [(0,1),(0,2),(1,3),(2,3),(1,4),(2,5),(3,6),(6,7),(6,8)]
    observations = {4: 0, 5: 0}
    size = 9
    for seed, states in ((7, (1,2)), (8, (3,4))):
        for _ in range(2):
            parent = size
            arcs.append((seed, parent))
            size += 1
            for s in states:
                observations[size] = s
                arcs.append((parent, size))
                size += 1
    net = Network(tuple(range(size)), tuple(arcs), 0)

    def dist(_, a, b):
        if a == b:
            return 0
        return 1 if 0 in (a, b) else 2

    return Problem(net, (0, 1, 2, 3, 4), observations, {}, dist)
