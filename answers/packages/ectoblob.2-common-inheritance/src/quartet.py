"""Exact first-coalescence quartet probabilities under Dirichlet inheritance."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def rising(x, n):
    return prod(x+i for i in range(n))


def inheritance(a, b, gamma, rho):
    """Probability of one specified two-parent assignment."""
    if a+b == 0:
        return Q(1)
    if rho == 0:
        return gamma**a * (1-gamma)**b
    if rho == 1:
        return Q(0) if a and b else gamma if a else (1-gamma)
    concentration = (1-rho)/rho
    return (rising(concentration*gamma,a) * rising(concentration*(1-gamma),b)
            / rising(concentration,a+b))


def mask_bits(mask):
    return [1 << i for i in range(4) if mask & (1 << i)]


def split_index(a, b):
    """Map a first coalescence to ab|cd, ac|bd, ad|bc order."""
    pair = a | b
    return {3:0,12:0,5:1,10:1,9:2,6:2}[pair]


def quartet_cf(bottom_up, leaf_nodes, parents, gamma, rho):
    """parents[node] gives (parent, edge attenuation) pairs in gamma order.

    The input order is a reverse topological ordering with root last.
    Only unabsorbed histories with no encountered coalescence are stored.
    """
    index = {node:i for i,node in enumerate(bottom_up)}
    initial = [0]*len(index)
    for bit, leaf in enumerate(leaf_nodes):
        initial[index[leaf]] |= 1 << bit
    states = {tuple(initial): Q(1)}
    results = [Q(0)]*3

    def traverse(mask, attenuation, mass):
        pairs = list(combinations(mask_bits(mask),2))
        if not pairs:
            return mass
        no_join = attenuation**len(pairs)
        for a,b in pairs:
            results[split_index(a,b)] += mass*(1-no_join)/len(pairs)
        return mass*no_join

    for i,node in enumerate(bottom_up):
        edges = tuple(parents.get(node, ()))
        new = defaultdict(Q)
        for configuration, mass in states.items():
            mask = configuration[i]
            if not edges:
                # All four lineages enter the common ancestral population.
                assert i == len(bottom_up)-1 and mask == 15
                for j in range(3):
                    results[j] += mass/3
                continue
            options = []
            if len(edges) == 1:
                options.append(((mask,),Q(1)))
            else:
                assert len(edges) == 2
                choice = mask
                while True:
                    remaining = mask ^ choice
                    p = inheritance(choice.bit_count(),remaining.bit_count(),gamma[node],rho)
                    options.append(((choice,remaining),p))
                    if choice == 0:
                        break
                    choice = (choice-1)&mask
            for masks,p in options:
                next_mass = p*mass
                if next_mass == 0:
                    continue
                destination = list(configuration)
                destination[i] = 0
                for (parent,attenuation), carried in zip(edges,masks):
                    assert index[parent] > i
                    next_mass = traverse(carried,attenuation,next_mass)
                    destination[index[parent]] |= carried
                if next_mass:
                    new[tuple(destination)] += next_mass
        states = new
    assert sum(results) == 1
    return tuple(results)


def cut_signature(cf):
    """Return the generically associated cut split, ignoring the dominant sign."""
    if len(set(cf)) == 1:
        return "star"
    for i in range(3):
        if cf[(i+1)%3] == cf[(i+2)%3]:
            return i
    return "blob"


def anomaly_32(rho, pendant_cherry, hybrid_1, hybrid_2, opposite):
    """Ane et al. Example 1 at gamma_1=gamma_2=1/2, in attenuation units."""
    mixed = (1-rho)/2
    same_each = (1-mixed)/2
    return (1-pendant_cherry + pendant_cherry*(
        mixed*opposite/3 + same_each*(2-2*(hybrid_1+hybrid_2)/3)
    ))
