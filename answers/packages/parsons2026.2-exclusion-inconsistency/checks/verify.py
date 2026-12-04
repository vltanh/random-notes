"""Exact counting and parameter bounds for the exclusion-only counterexample."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb


def ranked_mergers(forest):
    """Uniform-pair coalescence histories, one root tuple per ranked history."""
    if len(forest) == 1:
        yield forest[0]
        return
    for i, j in combinations(range(len(forest)), 2):
        merged = (forest[i], forest[j])
        yield from ranked_mergers(tuple(w for k, w in enumerate(forest)
                                        if k not in (i, j)) + (merged,))


def restrict(tree, selected, species):
    """Full-tree tags persist at the retained branching vertices."""
    if isinstance(tree, int):
        return frozenset([species[tree]]), (species[tree] if tree in selected else None)
    left, right = tree
    ls, ltree = restrict(left, selected, species)
    rs, rtree = restrict(right, selected, species)
    if ltree is None:
        subtree = rtree
    elif rtree is None:
        subtree = ltree
    else:
        subtree = bool(ls & rs), ltree, rtree
    return ls | rs, subtree


def cherries(tree):
    if isinstance(tree, int):
        return []
    _, left, right = tree
    if isinstance(left, int) and isinstance(right, int):
        return [frozenset([left, right])]
    return cherries(left) + cherries(right)


def result(tree, selected, species):
    _, reduced = restrict(tree, selected, species)
    tagged, left, right = reduced
    if tagged:
        return None
    if isinstance(left, int) or isinstance(right, int):
        three = right if isinstance(left, int) else left
        if three[0]:
            return None
    cherry = cherries(reduced)[0]
    complement = frozenset(range(4)) - cherry
    return min(tuple(sorted(cherry)), tuple(sorted(complement)))


def exhaustive(copies):
    species = [s for s, n in enumerate(copies) for _ in range(n)]
    cell = [[i for i, s in enumerate(species) if s == j] for j in range(4)]
    trees = counted = 0
    counts, fixed, shapes = Counter(), Counter(), Counter()
    first = tuple(c[0] for c in cell)
    for tree in ranked_mergers(tuple(range(len(species)))):
        trees += 1
        split = result(tree, first, species)
        fixed[split] += 1
        if split is not None:
            _, reduced = restrict(tree, first, species)
            balanced = not (isinstance(reduced[1], int) or isinstance(reduced[2], int))
            shapes[balanced, split] += 1
        for chosen in product(*cell):
            counts[result(tree, chosen, species)] += 1
            counted += 1
    assert counted == trees * copies[0] * copies[1] * copies[2] * copies[3]
    return trees, fixed, counts, shapes


def split_recursion(copies):
    """Independent check using coalescent root split sizes and rank symmetry."""
    species = [s for s, n in enumerate(copies) for _ in range(n)]
    focus = tuple(species.index(j) for j in range(4))
    splits = [frozenset([frozenset(q), frozenset(range(4)) - frozenset(q)])
              for q in [(0, 1), (0, 2), (0, 3)]]
    zero = (Fraction(0),) * 3

    @lru_cache(None)
    def score(subtree):
        selected = [j for j, x in enumerate(focus) if x in subtree]
        n = len(subtree)
        out = list(zero)
        for k in range(1, n):
            weight = Fraction(1, (n - 1) * comb(n, k))
            for left in combinations(sorted(subtree), k):
                right = subtree.difference(left)
                a = frozenset(j for j in selected if focus[j] in left)
                b = frozenset(selected) - a
                if not a or not b:
                    signed = score(frozenset(left) if a else right)
                elif set(species[x] for x in left).intersection(species[x] for x in right):
                    signed = zero
                elif len(a) == len(b):
                    signed = tuple(Fraction(int(frozenset([a, b]) == q)) for q in splits)
                elif len(selected) == 3:
                    cherry = a if len(a) == 2 else b
                    signed = tuple(Fraction(int(cherry in q)) for q in splits)
                else:
                    signed = score(frozenset(left) if len(a) == 3 else right)
                for i, x in enumerate(signed):
                    out[i] += weight * x
        return tuple(out)

    return score(frozenset(range(len(species))))


def check_counts():
    columns = [(0, 1), (0, 2), (0, 3)]
    for multiplicities, expected in [
        ((1, 1, 1, 1), [6, 6, 6]),
        ((2, 1, 1, 1), [29, 29, 29]),
        ((3, 1, 1, 1), None),
        ((2, 2, 1, 1), [236, 206, 206]),
        ((2, 1, 2, 1), [206, 236, 206]),
    ]:
        histories, first, all_scores, shapes = exhaustive(multiplicities)
        observed = [first[x] for x in columns]
        if expected is not None:
            assert observed == expected
        else:
            assert len(set(observed)) == 1
        assert split_recursion(multiplicities) == tuple(Fraction(x, histories) for x in observed)
        if multiplicities == (2, 2, 1, 1):
            assert [shapes[True, q] for q in columns] == [102, 84, 84]
            assert [shapes[False, q] for q in columns] == [134, 122, 122]
        factor = 1
        for n in multiplicities:
            factor *= n
        assert [all_scores[x] for x in columns] == [factor * x for x in observed]
        print(f"{multiplicities}: {histories} histories, fixed-tuple accepted counts {observed}")


def check_bounds():
    lam = Fraction(1, 10**7)
    eps, mu = lam**3, lam**4
    assert 1 - 6 * lam >= Fraction(1, 2)
    assert 1 - 2 * lam * eps >= Fraction(1, 2)
    assert Fraction(120, 1) / (1 - Fraction(11, 4) * lam) < 121
    assert 10 + 16 * lam * eps < 11
    assert 32 * (1 + eps) * lam < Fraction(1, 2)
    assert (1 - 7 * lam * eps) > 0
    retained = lam**2 / 2880 - 120 * eps - 121 * lam**3
    assert retained > 0
    bound = retained / 2 - 22 * lam * eps - 8192 * mu
    assert bound > lam**2 / 10**4
    print(f"Certified gap above λ²/{10**4} at λ={lam}, ε={eps}, μ={mu}.")


if __name__ == "__main__":
    check_counts()
    check_bounds()
