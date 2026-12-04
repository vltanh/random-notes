"""Exact tiny replays and an optional independent whole-path LP oracle."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import isclose, prod
from random import Random

from bounds import grid, segment_interval, solve_columns, triple_interval
from quality import Alignment, agreement, column_pairs, partner_assertions


def paths(lengths):
    outgoing = defaultdict(list)
    for arc in grid(lengths):
        outgoing[arc.tail].append(arc)

    def visit(node):
        if node == tuple(lengths):
            yield ()
        else:
            for arc in outgoing[node]:
                yield from ((arc, *tail) for tail in visit(arc.head))

    return list(visit((0,) * len(lengths)))


def as_alignment(path, lengths):
    names = tuple(f"T{i}" for i in range(len(lengths)))
    return Alignment(names, tuple("A" * n for n in lengths), tuple(a.column for a in path))


def probabilities(weighted_paths):
    den = sum(w for w, _ in weighted_paths)
    edge, pair = Counter(), Counter()
    for weight, path in weighted_paths:
        share = Fraction(weight, den)
        for arc in path:
            edge[arc] += share
            for item in column_pairs(arc.column):
                pair[item] += share
    return edge, pair


def check_scores():
    one = (1, 1, 1)
    path_list = paths(one)
    exact = next(p for p in path_list if len(p) == 1)
    split = next(p for p in path_list if len(p) == 3)
    only_pair = {}
    for p in path_list:
        matched = tuple(key for arc in p for key in column_pairs(arc.column))
        if len(matched) == 1:
            only_pair[matched[0]] = p
    low = [(1, p) for p in only_pair.values()]
    high = [(1, exact), (2, split)]
    assert probabilities(low)[1] == probabilities(high)[1]
    candidate = as_alignment(exact, one)
    risk_low, risk_high = [
        agreement(candidate, [(w, as_alignment(p, one)) for w, p in ensemble])
        for ensemble in (low, high)
    ]
    assert risk_low["partner_agreement"] == risk_high["partner_agreement"] == Fraction(1, 3)
    assert risk_low["mean_exact_column"] == 0 and risk_high["mean_exact_column"] == Fraction(1, 3)
    assert triple_interval(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)) == (0, Fraction(1, 3))

    checked = 0
    lengths = (2, 1, 1)
    path_list = paths(lengths)
    for candidate in map(lambda p: as_alignment(p, lengths), path_list):
        claims = set(claim for col in candidate.columns for claim in partner_assertions(col))
        for reference in map(lambda p: as_alignment(p, lengths), path_list):
            truth = set(claim for col in reference.columns for claim in partner_assertions(col))
            report = agreement(candidate, [(1, reference)])
            assert report["partner_agreement"] == Fraction(len(claims & truth), len(claims))
            assert report["partner_agreement"] == sum(
                item["assertions"] * item["partner_agreement"] for item in report["columns"]
            ) / len(claims)
            assert sum(x["assertions"] for x in report["columns"]) == len(claims)
            checked += 1

    triple_checks = 0
    for weights in product(range(4), repeat=5):
        n, a, b, c, t = weights
        total = sum(weights)
        if not total:
            continue
        p = tuple(Fraction(x + t, total) for x in (a, b, c))
        lo, hi = triple_interval(*p)
        assert lo <= Fraction(t, total) <= hi
        for endpoint in (lo, hi):
            law = (1 - sum(p) + 2 * endpoint, *(x - endpoint for x in p), endpoint)
            assert min(law) >= 0 and sum(law) == 1
        triple_checks += 1

    return checked, triple_checks


def whole_path_oracle(path_list, constraints, event):
    from scipy.optimize import linprog

    rows = [[int(probe(p)) for p in path_list] for _, probe in constraints]
    rows.append([1] * len(path_list))
    rhs = [float(value) for value, _ in constraints] + [1]
    c = [float(event(p)) for p in path_list]
    low = linprog(c, A_eq=rows, b_eq=rhs, method="highs")
    high = linprog([-v for v in c], A_eq=rows, b_eq=rhs, method="highs")
    assert low.success and high.success
    return low.fun, -high.fun


def evaluate(score, oracle):
    assert all(isclose(float(actual), expected, abs_tol=1e-8) for actual, expected in zip(score, oracle))


def check_flow():
    rng = Random(91425)
    grid_checks = score_checks = segment_checks = 0
    for lengths in ((1, 1), (2, 1), (2, 2), (1, 1, 1), (2, 1, 1), (2, 2, 1)):
        path_list = paths(lengths)
        arcs = tuple(grid(lengths))
        assert len(arcs) == prod(2*n+1 for n in lengths) - prod(n+1 for n in lengths)
        pair_keys = sorted({key for a in arcs for key in column_pairs(a.column)})
        cols = sorted({a.column for a in arcs}, key=str)
        for _ in range(10):
            chosen = rng.choices(path_list, k=5)
            weighted = [(rng.randint(1, 7), path) for path in chosen]
            edge, pair = probabilities(weighted)
            selected = rng.sample(pair_keys, rng.randint(0, len(pair_keys)))
            data = {key: pair[key] for key in selected}
            edge_data = {arc: edge[arc] for arc in rng.sample(arcs, 2)}
            weights = {col: Fraction(rng.choice((-3, -1, 1, 3)), 5) for col in rng.sample(cols, 3)}
            known = [(prob, lambda p, key=key: any(key in column_pairs(a.column) for a in p))
                     for key, prob in data.items()]
            known.extend((prob, lambda p, a=a: a in p) for a, prob in edge_data.items())
            pmin, pmax = solve_columns(lengths, data, weights, edge_data)
            estimate = whole_path_oracle(path_list, known, lambda p: sum(weights.get(a.column, 0) for a in p))
            evaluate((pmin.value, pmax.value), estimate)
            score_checks += 1

            through = Counter()
            for a, f in edge.items():
                through[a.tail] += f
            full_constraints = [(edge[arc], lambda p, arc=arc: arc in p) for arc in arcs]
            candidates = list({p[i:j] for p in chosen for i, j in combinations(range(len(p)+1), 2)})
            candidates.sort()
            for segment in rng.sample(candidates, min(10, len(candidates))):
                def contains(p):
                    return any(p[i:i+len(segment)] == segment for i in range(len(p)-len(segment)+1))

                estimate = whole_path_oracle(path_list, full_constraints, contains)
                evaluate(segment_interval(segment, through, edge), estimate)
                segment_checks += 1
        grid_checks += 1

    fake = {(0, 0, 1, 0): 1, (0, 0, 2, 0): 0, (1, 0, 2, 0): 1}
    try:
        solve_columns((1, 1, 1), fake, {})
    except ValueError as error:
        assert "infeasible" in str(error)
    else:
        raise AssertionError("An incompatible transitivity sample was accepted")
    data = {k: Fraction(1, 3) for k in fake}
    lo, hi = solve_columns((1, 1, 1), data, {(0, 0, 0): 1})
    assert (lo.value, hi.value) == (0, Fraction(1, 3))
    data = {key: Fraction(2, 5) for key in fake}
    a_score = {(0, 0, 0): 1}
    b_score = {column: Fraction(1, 3) for column in
               ((0, None, None), (None, 0, None), (None, None, 0))}
    a_bounds = tuple(c.value for c in solve_columns((1, 1, 1), data, a_score))
    b_bounds = tuple(c.value for c in solve_columns((1, 1, 1), data, b_score))
    difference = tuple(c.value for c in solve_columns((1, 1, 1), data, b_score | {(0, 0, 0): -1}))
    assert a_bounds == (Fraction(1, 10), Fraction(2, 5))
    assert b_bounds == (Fraction(3, 10), Fraction(3, 5))
    assert difference == (Fraction(1, 5), Fraction(1, 5))
    return grid_checks, score_checks, segment_checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lp", action="store_true", help="also run the SciPy oracle")
    args = parser.parse_args()
    agreements, triples = check_scores()
    print(f"Checked {agreements} complete-alignment score comparisons and {triples} three-residue laws")
    if args.lp:
        grids, objectives, segments = check_flow()
        print(f"Compared {objectives} certified signed scores and {segments} segment ranges with "
              f"whole-path LPs on {grids} alignment grids")


if __name__ == "__main__":
    main()
