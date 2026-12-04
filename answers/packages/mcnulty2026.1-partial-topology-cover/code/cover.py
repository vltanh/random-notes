"""Finite completion-cover guarantees under the multispecies coalescent."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod


def rate(lineages):
    return lineages * (lineages - 1) // 2


@cache
def transition_coefficients(initial, final):
    """Coefficients of the count transition in q = exp(-t)."""
    if not 1 <= final <= initial:
        return ()
    decay = rate(initial)
    if initial == final:
        return ((decay, Fraction(1)),)

    terms = Counter()
    for degree, coefficient in transition_coefficients(initial - 1, final):
        integrated = rate(initial) * coefficient / (decay - degree)
        terms[degree] += integrated
        terms[decay] -= integrated
    return tuple(terms.items())


@cache
def transition(initial, final, q):
    return sum(coefficient * q ** power
               for power, coefficient in transition_coefficients(initial, final))


def convolution(left, right):
    combined = [0] * (len(left) + len(right) - 1)
    for a, mass_a in enumerate(left):
        for b, mass_b in enumerate(right):
            combined[a + b] += mass_a * mass_b
    return combined


def transmit(left, right, q):
    before = convolution(left, right)
    return (0,) + tuple(
        sum(before[m] * transition(m, s, q) for m in range(s, len(before)) if before[m])
        for s in range(1, len(before)))


def leaves(tree):
    if isinstance(tree, str):
        return (tree,)
    return tuple(label for child in tree for label in leaves(child))


def freeze(tree):
    """Convert a JSON tree to immutable clades, validating all leaves."""
    def visit(node):
        if isinstance(node, str) and node:
            return node
        if not isinstance(node, (tuple, list)) or len(node) < 2:
            raise ValueError("a species clade must be a label or have at least two children")
        return tuple(visit(child) for child in node)
    frozen = visit(tree)
    names = leaves(frozen)
    if len(names) != len(set(names)):
        raise ValueError("duplicate leaf labels")
    return frozen


def all_clades(tree):
    yield frozenset(leaves(tree))
    if not isinstance(tree, str):
        for child in tree:
            yield from all_clades(child)


def edge_model(tree, default, caps=None):
    """Create the q values used for the shortest admissible edges."""
    default = Fraction(default)
    caps = {frozenset(side): Fraction(q) for side, q in (caps or {}).items()}
    allowed = set(all_clades(tree))
    allowed.remove(frozenset(leaves(tree)))
    if set(caps) - allowed:
        raise ValueError("edge caps must refer to proper clades of the input topology")
    if not 0 <= default <= 1 or any(not 0 <= cap <= default for cap in caps.values()):
        raise ValueError("q caps must be between zero and the default q cap in [0, 1]")
    return lambda side: caps.get(side, default)


@dataclass(frozen=True)
class Profile:
    tree: tuple | str
    taxa: frozenset
    mass: tuple
    internal_bound: Fraction


def edge_success(profile, loci):
    return 1 if len(profile.taxa) == 1 else 1 - (1 - profile.mass[1]) ** loci


def root_success(left, right, loci):
    if min(len(left.taxa), len(right.taxa)) == 1:
        return 1
    return 1 - ((1 - left.mass[1]) * (1 - right.mass[1])) ** loci


def terminal(label):
    return Profile(label, frozenset([label]), (0, Fraction(1)), Fraction(1))


def merge(left, right, q_for, loci):
    labels = left.taxa | right.taxa
    product_bound = left.internal_bound * right.internal_bound
    product_bound *= edge_success(left, loci) * edge_success(right, loci)
    return Profile((left.tree, right.tree), labels,
                   transmit(left.mass, right.mass, q_for(labels)), product_bound)


def worse_or_equal(first, second):
    if first.internal_bound > second.internal_bound:
        return False
    cumulative_gap = 0
    for a, b in zip(first.mass, second.mass, strict=True):
        cumulative_gap += b - a
        if cumulative_gap < 0:
            return False
    return True


def pareto_insert(frontier, candidate):
    if any(worse_or_equal(old, candidate) for old in frontier):
        return
    frontier[:] = [old for old in frontier if not worse_or_equal(candidate, old)]
    frontier.append(candidate)


def bipartitions(mask):
    first = mask & -mask
    side = (mask - 1) & mask
    while side:
        if side & first:
            yield side, mask ^ side
        side = (side - 1) & mask


def worst_refinement(tree, q_for, loci):
    """Return the minimum associated-product guarantee and one attaining tree."""
    if loci < 0:
        raise ValueError("locus count must be nonnegative")
    if isinstance(tree, str):
        return Fraction(1), tree

    def block(part, is_root=False):
        if isinstance(part, str):
            return [terminal(part)]
        groups = {1 << i: block(child) for i, child in enumerate(part)}
        full_mask = (1 << len(part)) - 1
        for mask in range(1, full_mask + 1):
            if mask in groups or (is_root and mask == full_mask):
                continue
            candidates = []
            for a, b in bipartitions(mask):
                for left in groups[a]:
                    for right in groups[b]:
                        pareto_insert(candidates, merge(left, right, q_for, loci))
            groups[mask] = candidates
        if not is_root:
            return groups[full_mask]
        candidates = (
            (left.internal_bound * right.internal_bound * root_success(left, right, loci),
             (left.tree, right.tree))
            for a, b in bipartitions(full_mask)
            for left in groups[a] for right in groups[b]
        )
        return min(candidates, key=lambda entry: entry[0])

    return block(tree, is_root=True)


def split_targets(tree):
    """Map each nontrivial unrooted split to its one or two completion edges."""
    full = frozenset(leaves(tree))
    targets = {}
    for side in all_clades(tree):
        other = full - side
        if min(len(side), len(other)) < 2:
            continue
        rank = lambda choice: (len(choice), tuple(sorted(choice)))
        key = min(side, other, key=rank)
        targets.setdefault(key, set()).add(side)
    return {key: frozenset(witnesses) for key, witnesses in targets.items()}


def no_completion(tree, q_for, forbidden):
    """One-locus subprobability of no completion on any forbidden edge."""
    if isinstance(tree, str):
        return Fraction(1)

    def visit(part):
        if isinstance(part, str):
            return (0, Fraction(1))
        left, right = part
        taxa = frozenset(leaves(part))
        mass = list(transmit(visit(left), visit(right), q_for(taxa)))
        if taxa in forbidden:
            mass[1] = 0
        return mass

    left, right = tree
    return sum(visit(left)) * sum(visit(right))


def block_probability(tree, q_for, loci, target_edges):
    """Exact cover by the sufficient events in one block of splits."""
    total = Fraction(0)
    witnesses = tuple(target_edges)
    for size in range(len(witnesses) + 1):
        for misses in combinations(witnesses, size):
            forbidden = frozenset().union(*misses)
            total += (-1) ** size * no_completion(tree, q_for, forbidden) ** loci
    return total


def block_guarantee(tree, q_for, loci, block_size):
    if block_size < 1:
        raise ValueError("block size must be positive")
    targets = split_targets(tree)
    keys = sorted(targets, key=lambda side: (len(side), tuple(sorted(side))))
    return prod((block_probability(tree, q_for, loci,
                                   [targets[key] for key in keys[index:index + block_size]])
                 for index in range(0, len(keys), block_size)), start=Fraction(1))


@cache
def balanced_mass(size, q):
    if size == 1:
        return (0, Fraction(1))
    return transmit(balanced_mass(size // 2, q), balanced_mass((size + 1) // 2, q), q)


def topology_free(size, q, loci):
    """Original union bound and its associated-product improvement."""
    failures = [(1 - balanced_mass(n, q)[1]) ** loci for n in range(2, size - 1)]
    return max(Fraction(0), 1 - sum(failures)), prod((1 - x for x in failures), start=Fraction(1))
