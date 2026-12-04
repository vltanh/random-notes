"""Exact checks for the original per-locus quartet-class objective."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import subprocess


SPLITS = ((0, 1), (0, 2), (0, 3))


def histories(forest):
    if len(forest) == 1:
        yield forest[0]
        return
    for i, j in combinations(range(len(forest)), 2):
        rest = tuple(tree for k, tree in enumerate(forest) if k not in (i, j))
        yield from histories(rest + ((forest[i], forest[j]),))


def canonical(pair):
    return min(tuple(sorted(pair)), tuple(i for i in range(4) if i not in pair))


def restricted(tree, marked, species):
    """Preserve the identity and full-tree tag of a retained internal node."""
    if isinstance(tree, int):
        return {species[tree]}, species[tree] if tree in marked else None
    sl, left = restricted(tree[0], marked, species)
    sr, right = restricted(tree[1], marked, species)
    if left is None:
        reduced = right
    elif right is None:
        reduced = left
    else:
        reduced = bool(sl & sr), left, right, tree
    return sl | sr, reduced


def cherry(tree):
    if isinstance(tree, int):
        return None
    _, left, right, _ = tree
    if isinstance(left, int) and isinstance(right, int):
        return left, right
    return cherry(left) or cherry(right)


def anchored_quartet(tree, marked, species):
    _, quartet = restricted(tree, marked, species)
    tag, left, right, anchor = quartet
    if tag:
        return None
    pectinate = isinstance(left, int) or isinstance(right, int)
    if pectinate:
        inner = right if isinstance(left, int) else left
        if inner[0]:
            return None
        anchor = inner[3]
    return anchor, canonical(cherry(quartet)), pectinate


def by_quartets(tree, cells, species):
    classes = {}
    for chosen in product(*cells):
        hit = anchored_quartet(tree, chosen, species)
        if hit is not None:
            anchor, split, pectinate = hit
            assert classes.setdefault(anchor, (split, pectinate)) == (split, pectinate)
    return classes


def by_species_sets(tree, species):
    """Zhang et al. Lemma 2 specialized to one set of four species."""
    masks = {}

    def assign(node):
        if isinstance(node, int):
            labels = frozenset((species[node],))
        else:
            labels = assign(node[0]) | assign(node[1])
        masks[node] = labels
        return labels

    def traverse(node, exterior):
        if isinstance(node, int):
            return
        left, right = node
        a, b = masks[left], masks[right]
        speciation = not (a & b)
        if speciation:
            assert not ((a | b) & exterior)
            if len(a) == len(b) == 2:
                yield node, (canonical(a), False)
            elif sorted([len(a), len(b)]) == [1, 2] and len(exterior) == 1:
                two = a if len(a) == 2 else b
                yield node, (canonical(two), True)
        yield from traverse(left, exterior | b if speciation else exterior)
        yield from traverse(right, exterior | a if speciation else exterior)

    assign(tree)
    return dict(traverse(tree, frozenset()))


def serialize(tree, species):
    if isinstance(tree, int):
        return str(species[tree])
    return "-1 " + serialize(tree[0], species) + " " + serialize(tree[1], species)


def check_counts(native=None):
    native_inputs = []
    native_expected = []
    fixtures = {
        (1, 1, 1, 1): (6, 6, 6),
        (2, 1, 1, 1): (38, 38, 38),
        (3, 1, 1, 1): (390, 390, 390),
        (2, 2, 1, 1): (452, 420, 420),
        (2, 1, 2, 1): (420, 452, 420),
        (2, 1, 1, 2): (420, 420, 452),
    }
    for copies, expected in fixtures.items():
        species = [s for s, n in enumerate(copies) for _ in range(n)]
        cells = [[i for i, v in enumerate(species) if v == s] for s in range(4)]
        score, shape = Counter(), Counter()
        n_histories = 0
        for tree in histories(tuple(range(len(species)))):
            anchors = by_quartets(tree, cells, species)
            assert anchors == by_species_sets(tree, species)
            score.update(s for s, _ in anchors.values())
            shape.update(anchors.values())
            n_histories += 1
            if native is not None:
                native_inputs.append(serialize(tree, species))
                per_tree = Counter(s for s, _ in anchors.values())
                native_expected.append(tuple(per_tree[s] for s in SPLITS))
        scores = tuple(score[s] for s in SPLITS)
        assert scores == expected
        if copies == (2, 2, 1, 1):
            assert tuple(shape[s, False] for s in SPLITS) == (156, 138, 138)
            assert tuple(shape[s, True] for s in SPLITS) == (296, 282, 282)
        print(f"{copies}: {n_histories} histories, class totals {scores}")
    if native is not None:
        in_data = str(len(native_inputs)) + "\n" + "\n".join(native_inputs) + "\n"
        out = subprocess.run([str(native.resolve())], input=in_data, capture_output=True,
                             text=True, check=True)
        actual = [tuple(map(int, line.split())) for line in out.stdout.splitlines()]
        assert actual == native_expected
        print(f"Verified pinned native objective and support scores for {len(actual)} rooted cases.")


def check_bounds():
    lam = Fraction(1, 10**7)
    eps, mu = lam**3, lam**4
    effect = Fraction(452 - 420, 2700)
    assert effect == Fraction(8, 675)
    reference_lower = effect * Fraction(1, 2) * Fraction(1, 8)**2
    assert reference_lower == Fraction(1, 10800)
    retained = lam**2 * reference_lower - 120 * eps - 121 * lam**3
    assert retained > 0
    overall = retained / 2 - 22 * lam * eps - 8192 * mu
    assert overall > lam**2 / 30000
    print("The explicit positive rates give a gap above λ²/30000.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", type=Path, help="compiled oracle-rooted C++ harness")
    args = parser.parse_args()
    check_counts(args.native)
    check_bounds()
