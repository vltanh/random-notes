"""Exact checks for the ordered-block and pooled-determinant results."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def probability_column(arcs, leaves, q, mu, column):
    out = Q(0)
    for labels in product(range(q), repeat=len(arcs) + 1):
        if tuple(labels[i] for i in leaves) == column:
            p = Q(1, q)
            for u, v in arcs:
                p *= (1 - (q - 1) * mu) if labels[u] == labels[v] else mu
            out += p
    return out


def leaf_distances(arcs, leaves):
    graph = [[] for _ in range(len(arcs) + 1)]
    for u, v in arcs:
        graph[u].append(v)
        graph[v].append(u)

    def distances(x, par, d, out):
        out[x] = d
        for y in graph[x]:
            if y != par:
                distances(y, x, d + 1, out)

    result = []
    for i, j in combinations(range(len(leaves)), 2):
        out = {}
        distances(leaves[i], -1, 0, out)
        result.append(out[leaves[j]])
    return result


def check_emissions():
    # The root has two tree children (1 and 2), both parents of reticulation 3.
    leaves = (4, 5, 6)
    common = ((0, 1), (0, 2), (1, 4), (2, 5), (3, 6))
    tree_pair = [common + ((u, 3),) for u in (1, 2)]
    metrics = [leaf_distances(T, leaves) for T in tree_pair]
    assert metrics[0] != metrics[1]
    assert [sum(d)//2 for d in metrics] == [6, 6]
    count = 0
    for q in (2, 3):
        mu = Q(1, 2 * q + 1)
        for tree, metric in zip(tree_pair, metrics):
            law = {c: probability_column(tree, leaves, q, mu, c)
                   for c in product(range(q), repeat=3)}
            assert sum(law.values()) == 1
            for (i, j), distance in zip(combinations(range(3), 2), metric):
                match = sum(p for c, p in law.items() if c[i] == c[j])
                assert (q * match - 1) / (q - 1) == (1 - q * mu)**distance
                count += 1
    return count


def check_transition():
    for r in range(5):
        for p in (Q(1, 5), Q(1, 2), Q(3, 4)):
            states = range(1 << r)
            def transition(a, b):
                h = (a ^ b).bit_count()
                return p**h * (1-p)**(r-h)
            for a in states:
                assert sum(transition(a, b) for b in states) == 1
                assert sum(transition(b, a) for b in states) == 1
            for mask in states:
                eigenvalue = (1 - 2*p)**mask.bit_count()
                for a in states:
                    value = sum(transition(a, b)*(-1)**(b & mask).bit_count() for b in states)
                    assert value == eigenvalue * (-1)**(a & mask).bit_count()


def triple_shape(values, tolerance):
    tied = [(i, j) for i, j in combinations(range(3), 2)
            if abs(values[i] - values[j]) <= tolerance]
    if len(tied) == 1:
        return "cherry", next(i for i in range(3) if i not in tied[0])
    if not tied:
        return "four-cycle", min(range(3), key=values.__getitem__)
    return None


def determinant(matrix):
    size = len(matrix)
    return sum(
        (-1)**sum(p[i] > p[j] for i, j in combinations(range(size), 2))
        * prod(matrix[i][p[i]] for i in range(size))
        for p in permutations(range(size))
    )


def check_determinant_triples():
    # Include the 3_2-cycle signature with the cherry determinant below the tie.
    # Indices represent the ab, ac, bc pairs.
    examples = (
        ((Q(3, 16), Q(1, 8), Q(1, 8)), ("cherry", 0)),
        ((Q(1, 16), Q(1, 8), Q(1, 8)), ("cherry", 0)),
        ((Q(3, 16), Q(1, 8), Q(1, 16)), ("four-cycle", 2)),
    )
    tolerance = Q(1, 40)
    errors = (-tolerance/4, Q(0), tolerance/4)
    checked = 0
    for (values, (shape, index)), order, noise in product(
            examples, permutations(range(3)), product(errors, repeat=3)):
        observed = tuple(values[i] + error for i, error in zip(order, noise))
        assert triple_shape(observed, tolerance) == (shape, order.index(index))
        checked += 1
    assert triple_shape((0, tolerance, 2*tolerance), tolerance) is None
    assert triple_shape((0, 0, 0), tolerance) is None
    return checked


def check_determinant_bound():
    for k in (2, 3, 4):
        diagonal = tuple(tuple(Q(i == j, k) for j in range(k)) for i in range(k))
        uniform = tuple(tuple(Q(1, k*k) for _ in range(k)) for _ in range(k))
        matrices = [tuple(tuple(t*a + (1-t)*b for a, b in zip(row_a, row_b))
                          for row_a, row_b in zip(diagonal, uniform))
                    for t in (Q(0), Q(1, 7), Q(1, 2), Q(4, 5), Q(1))]
        for a, b in combinations(matrices, 2):
            delta = max(abs(x-y) for row_a, row_b in zip(a, b)
                        for x, y in zip(row_a, row_b))
            assert abs(determinant(a) - determinant(b)) <= Q(k*k, (k-1)**(k-1))*delta
    for sizes in product(range(1, 5), repeat=4):
        effective = Q(sum(sizes)**2, sum(s*s for s in sizes))
        assert effective >= Q(sum(sizes), max(sizes)) >= Q(len(sizes), max(sizes))

    # The pooled CFN correlation is the arithmetic mean. The correlation at
    # the mean displayed length is the geometric mean of the components.
    a, b = Q(1, 4), Q(1, 16)
    assert ((a+b)/2)**2 > a*b


def main():
    count = check_emissions()
    check_transition()
    print(f"Verified {count} exact emission match probabilities and tensor transition eigenpairs.")
    triples = check_determinant_triples()
    check_determinant_bound()
    print(f"Verified {triples} exact perturbed triple calls and the determinant and locus examples.")


if __name__ == "__main__":
    main()
