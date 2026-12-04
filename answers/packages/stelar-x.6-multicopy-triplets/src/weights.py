"""Exact copy-normalized STELAR-X rooted and outgroup-anchored scores."""

from collections import Counter, defaultdict
from fractions import Fraction


def pair_mass(mass, square):
    return Fraction(mass * mass - square, 2)


def subtree_moments(children, labels, root, first, second, outgroup=None, speciation=()):
    """Compute moments and tagged pair counts using small-to-large leaf merges."""
    color = {label: 0 for label in first}
    color.update({label: 1 for label in second})
    if outgroup is not None:
        color[outgroup] = 2
    multiplicity = Counter(labels.values())
    taxa = tuple(sum(s in color and color[s] == i for s in multiplicity) for i in range(3))
    order = [root]
    for v in order:
        order.extend(children[v])
    bags, sizes, mass, square, orthology = {}, {}, {}, {}, {}
    for v in reversed(order):
        if not children[v]:
            s = labels[v]
            sizes[v] = 1
            first_moment, second_moment = [0, 0, 0], [0, 0, 0]
            bags[v] = {}
            if s in color:
                value = Fraction(1, multiplicity[s])
                bags[v][s] = value
                first_moment[color[s]] = value
                second_moment[color[s]] = value * value
            mass[v], square[v] = first_moment, second_moment
            orthology[v] = (0, 0)
            continue

        sizes[v] = sum(sizes[u] for u in children[v])
        heavy = max(children[v], key=sizes.__getitem__)
        bag = bags.pop(heavy)
        total, squares = mass[heavy].copy(), square[heavy].copy()
        pair = [sum(orthology[u][i] for u in children[v]) for i in range(2)]
        for u in children[v]:
            if u == heavy:
                continue
            overlap = [0, 0, 0]
            for s, amount in bags.pop(u).items():
                old = bag.get(s, 0)
                overlap[color[s]] += old * amount
                bag[s] = old + amount
            if v in speciation:
                for i in (0, 1):
                    pair[i] += total[i] * mass[u][i] - overlap[i]
            total = [a + b for a, b in zip(total, mass[u])]
            squares = [a + b + 2 * d for a, b, d in zip(squares, square[u], overlap)]
        bags[v], mass[v], square[v], orthology[v] = bag, total, squares, pair
    return order, taxa, mass, square, orthology


def rooted_transition(children, labels, root, first, second, speciation=()):
    """All triplet weight and the orthologous component of one A|B transition."""
    speciation = frozenset(speciation)
    order, _, mass, square, orth = subtree_moments(
        children, labels, root, first, second, speciation=speciation)
    total, tagged = Fraction(0), Fraction(0)
    for v in order:
        for u in children[v]:
            for i, j in ((0, 1), (1, 0)):
                other = mass[v][j] - mass[u][j]
                total += pair_mass(mass[u][i], square[u][i]) * other
                if v in speciation:
                    tagged += orth[u][i] * other
    return total, tagged


def anchored_transition(children, labels, root, first, second, outgroup):
    """Expected outgroup-rooted transition, without rerooting at each copy."""
    order, taxa, mass, square, _ = subtree_moments(
        children, labels, root, first, second, outgroup)
    if taxa[2] != 1:
        return Fraction(0)
    result = Fraction(0)
    for v in order:
        if not children[v]:
            continue
        arms = [(mass[u], square[u]) for u in children[v]]
        if v != root:
            arms.append(([n - m for n, m in zip(taxa, mass[v])],
                         [n - 2 * m + q for n, m, q in zip(taxa, mass[v], square[v])]))
        for i, j in ((0, 1), (1, 0)):
            total_arm_pairs = sum(pair_mass(m[i], q[i]) for m, q in arms)
            same_arm_jo = sum(m[j] * m[2] for m, _ in arms)
            for m, q in arms:
                within = pair_mass(m[i], q[i])
                outside = pair_mass(taxa[i] - m[i], taxa[i] - 2 * m[i] + q[i])
                across = outside - (total_arm_pairs - within)
                other_across = (taxa[j] - m[j]) * (1 - m[2]) - same_arm_jo + m[j] * m[2]
                result += within * other_across + across * m[j] * m[2]
    return result / 2


def solve(taxa, transitions, weight):
    """STELAR's unchanged maximum-weight recurrence on legal candidate splits."""
    full = frozenset(taxa)
    by_cluster = defaultdict(list)
    for a, b in transitions:
        a, b = frozenset(a), frozenset(b)
        if not a or not b or a & b or not (a | b) <= full:
            raise ValueError("candidate splits must have two disjoint nonempty species sets")
        by_cluster[a | b].append((a, b))
    best = {frozenset((s,)): (0, s) for s in full}
    for cluster in sorted(by_cluster, key=len):
        available = []
        for a, b in by_cluster[cluster]:
            if a in best and b in best:
                left_cost, left = best[a]
                right_cost, right = best[b]
                available.append((left_cost + right_cost + weight(a, b), (left, right)))
        if available:
            best[cluster] = max(available, key=lambda entry: entry[0])
    if full not in best:
        raise ValueError("no rooted binary candidate tree on all species")
    return best[full]
