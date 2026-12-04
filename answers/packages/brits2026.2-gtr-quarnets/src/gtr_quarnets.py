"""Exact population trinet and quarnet tests given a rational orthogonal basis."""
from itertools import combinations, product
from math import prod

SPLITS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))


def moment(table, basis, taxa, modes):
    return sum(probability * prod(basis[h][pattern[t]] for t, h in zip(taxa, modes))
               for pattern, probability in table.items())


def basis_norms(pi, basis):
    return tuple(sum(p * v**2 for p, v in zip(pi, mode)) for mode in basis)


def pair_moments(table, pi, basis, a, b):
    return tuple(moment(table, basis, (a, b), (h, h)) / norm
                 for h, norm in enumerate(basis_norms(pi, basis)))


def arms_squared(x, y, z):
    """Recover positive arm squares from pair moments on uv, uz, vz."""
    return (x*y/z, x*z/y, y*z/x)


def star_scores(table, pi, basis, taxa, pairs):
    """Report failed mode triples, testing squares and sign exactly."""
    a, b, c = sorted(taxa)
    arms = tuple(arms_squared(*vals)
                 for vals in zip(pairs[a, b], pairs[a, c], pairs[b, c]))
    for i, j, k in product(range(len(basis)), repeat=3):
        C = sum(p * a * b * c for p, a, b, c in zip(pi, basis[i], basis[j], basis[k]))
        actual = moment(table, basis, (a, b, c), (i, j, k))
        expected_squared = C**2 * arms[i][0] * arms[j][1] * arms[k][2]
        if actual**2 != expected_squared or C * actual < 0:
            yield (i, j, k)


def restricted_growth(n):
    if n == 0:
        yield ()
    elif n == 1:
        yield (0,)
    else:
        for prefix in restricted_growth(n - 1):
            for label in range(max(prefix) + 2):
                yield (*prefix, label)


def partition_masses(table, pi):
    """Invert the observed F81 equality patterns for four leaves."""
    partitions = sorted(restricted_growth(4), key=lambda p: -len(set(p)))
    masses = {}
    for pattern in partitions:
        residual = table[pattern]
        for fine, mass in masses.items():
            assigned = {}
            for block, state in zip(fine, pattern):
                if assigned.setdefault(block, state) != state:
                    break
            else:
                residual -= mass * prod(pi[s] for s in assigned.values())
        masses[pattern] = residual / prod(pi[s] for s in set(pattern))
    return masses


def canonical(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def shape_and_split(table, pi, basis, equal_input=False):
    """Return a four-leaf shape and its split, or its hybrid and middle."""
    pairs = {pair: pair_moments(table, pi, basis, *pair)
             for pair in combinations(range(4), 2)}
    failed = [t for t in combinations(range(4), 3)
              if next(star_scores(table, pi, basis, t, pairs), None) is not None]

    def q(a, b, h=1):
        return pairs[tuple(sorted((a, b)))][h]

    if not failed:
        a, b, c, d = max(SPLITS, key=lambda pairing:
                         q(pairing[0], pairing[1]) * q(pairing[2], pairing[3]))
        return ("tree", canonical(a, b, c, d))
    if len(failed) == 2:
        first, second = failed
        a, b = set(first) & set(second)
        c, d = set(range(4)) - {a, b}
        return ("single triangle", canonical(a, b, c, d))
    if len(failed) == 3:
        rest, = set(combinations(range(4), 3)) - set(failed)
        z, = set(range(4)) - set(rest)
        a, b, c = rest
        arms = arms_squared(q(a, b), q(a, c), q(b, c))
        center = min(zip(rest, arms), key=lambda row: q(row[0], z)**2 / row[1])[0]
        return ("four cycle", (z, center))
    if len(failed) != 4:
        raise ValueError("the supplied distribution is outside the classified shapes")

    candidates = []
    for a, b, c, d in SPLITS:
        if all(q(a, c, h)*q(b, d, h) == q(a, d, h)*q(b, c, h)
               for h in range(1, len(basis))):
            candidates.append(canonical(a, b, c, d))
    if len(candidates) == 1:
        return ("double triangle", candidates[0])
    if not equal_input:
        return ("double triangle", None)
    masses = partition_masses(table, pi)
    positive = [masses[pattern] > 0 for pattern in ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))]
    index, = [i for i, survives in enumerate(positive) if survives]
    return ("double triangle", canonical(*SPLITS[index]))
