"""Independent exhaustive checks for anchored regional gap calibration."""

from fractions import Fraction
from itertools import combinations, product
from math import isclose, log
from random import Random

from regional import align, anchors, contrast_sums, estimate_q, pair_align, regional_parameters, star_align


def all_alignments(rows):
    def visit(indices):
        if indices == tuple(map(len, rows)):
            yield tuple("" for _ in rows)
            return
        choices = [(0, 1) if i < len(row) else (0,) for row, i in zip(rows, indices)]
        for steps in product(*choices):
            if any(steps):
                prefix = tuple(row[i] if d else "-" for row, i, d in zip(rows, indices, steps))
                following = tuple(i + d for i, d in zip(indices, steps))
                for rest in visit(following):
                    yield tuple(a + tail for a, tail in zip(prefix, rest))

    return visit((0,) * len(rows))


def direct_score(a, b, extension, opening, mismatch):
    previous = None
    cost, gaps = 0, 0
    for x, y in zip(a, b):
        if x == y == "-":
            continue
        if x == "-" or y == "-":
            direction = x == "-"
            cost += extension + (opening if previous != direction else 0)
            previous = direction
            gaps += 1
        else:
            cost += mismatch * (x != y)
            previous = None
    return cost, gaps


def check_statistics():
    geometric_cases = 0
    for q in (Fraction(1, 10), Fraction(1, 2), Fraction(9, 10), Fraction(19, 20)):
        for d in range(-8, 9):
            d_mass = (1 - q) * q**abs(d) / (1 + q)
            for c in range(8):
                joined = (1 - q)**2 * q**(abs(d) + 2*c)
                assert joined == d_mass * (1 - q*q) * q**(2*c)
                x = c + max(d, 0)
                y = c + max(-d, 0)
                assert x - y == d and x + y == abs(d) + 2*c
                geometric_cases += 1

    q_checks = 0
    previous = 0
    for i in range(100):
        mean = i / 11
        q = estimate_q(mean)
        ll = lambda x: log(1 - x) - log(1 + x) + mean * log(x)
        assert q >= previous and 0 < q < 1
        assert all(ll(q) + 1e-12 >= ll(x / 100) for x in range(3, 99))
        if 0.03 < q < 0.98:
            assert isclose(2*q/(1-q*q), mean, abs_tol=2e-14)
        previous = q
        q_checks += 1

    rank_checks = 0
    for k in (2, 3, 4, 5):
        for lengths in product(range(5), repeat=k):
            naive = [sum(abs(x-y) for y in lengths) for x in lengths]
            assert naive == contrast_sums(lengths)
            _, _, p = regional_parameters(lengths)
            assert all(sum(val <= cutoff for val in p) <= cutoff * k for cutoff in p)
            rank_checks += 1
    return geometric_cases, q_checks, rank_checks


def check_alignments():
    pair_checks = star_checks = 0
    words = ["".join(s) for n in range(4) for s in product("AC", repeat=n)]
    for a, b in product(words, repeat=2):
        truth = list(all_alignments((a, b)))
        previous = -1
        for extension in (4, 2, 1, 0.5):
            obtained = pair_align(a, b, extension, 0.5, 2)
            assert obtained.left.replace("-", "") == a and obtained.right.replace("-", "") == b
            score, gaps = direct_score(obtained.left, obtained.right, extension, 0.5, 2)
            assert obtained.cost == score == min(direct_score(x, y, extension, 0.5, 2)[0]
                                                for x, y in truth)
            assert gaps >= previous
            previous = gaps
            pair_checks += 1

    for rows in product(words[:7], repeat=3):
        center, cost, found = star_align(rows, 1, 0.5, 2)
        exact = [float("inf")] * 3
        for candidate in all_alignments(rows):
            for i in range(3):
                c = sum(direct_score(candidate[i], candidate[j], 1, 0.5, 2)[0]
                        for j in range(3) if j != i)
                exact[i] = min(exact[i], c)
        assert cost == exact[center] == min(exact)
        score = sum(direct_score(found[center], found[j], 1, 0.5, 2)[0]
                    for j in range(3) if j != center)
        assert cost == score
        assert tuple(s.replace("-", "") for s in found) == rows
        star_checks += 1

    assert direct_score(*pair_align("AC", "CA", 4, 0.5, 2)[1:], 4, 0.5, 2)[1] == 0
    assert direct_score(*pair_align("AC", "CA", 0.5, 0.5, 2)[1:], 0.5, 0.5, 2)[1] == 2
    return pair_checks, star_checks


def check_anchors():
    rng = Random(412135)
    checks = 0
    for _ in range(120):
        rows = tuple("GGGA" + "".join(rng.choice("AC") for _ in range(rng.randint(1, 5)))
                     + "TGGG" for _ in range(3))
        width = 3
        candidates = sorted({rows[0][i:i+width] for i in range(len(rows[0])-width+1)})
        candidates = [(motif, tuple(r.find(motif) for r in rows)) for motif in candidates
                      if all(r.find(motif) >= 0 and r.find(motif, r.find(motif)+1) < 0 for r in rows)]

        def valid(chain):
            ordered = sorted(chain, key=lambda a: a[1][0])
            return all(all(x + width <= y for x, y in zip(a[1], b[1]))
                       for a, b in zip(ordered, ordered[1:]))

        best = max(size for size in range(len(candidates)+1) if any(
            valid(chain) for chain in combinations(candidates, size)))
        chain = anchors(rows, width)
        assert len(chain) == best and valid(chain)
        permuted = anchors(rows[::-1], width)
        assert tuple(a.motif for a in chain) == tuple(a.motif for a in permuted)
        assert tuple(a.offsets[::-1] for a in chain) == tuple(a.offsets for a in permuted)
        aligned, _, _ = align(rows, width)
        assert len({len(x) for x in aligned}) == 1
        assert tuple(s.replace("-", "") for s in aligned) == rows
        assert all(any(s != "-" for s in col) for col in zip(*aligned))
        checks += 1
    return checks


def check_flag_fixture():
    rows = ("TTTGACGGG",) * 30 + ("TTTG" + "A"*24 + "CGGG",)
    msa, chain, report = align(rows, 4, center=0)
    assert tuple(x.replace("-", "") for x in msa) == rows
    assert tuple(anchor.motif for anchor in chain) == ("TTTG", "ACGG")
    assert [item["mean_absolute_contrast"] for item in report] == ["0", "46/31", "0"]
    assert report[1]["q"] > report[0]["q"] == report[2]["q"]
    threshold = Fraction(1, 10*len(report))
    assert [Fraction(r["p_values"][-1]) <= threshold for r in report] == [False, True, False]


if __name__ == "__main__":
    geometric, calibration, ranks = check_statistics()
    pairs, stars = check_alignments()
    chain = check_anchors()
    check_flag_fixture()
    print(f"Checked {geometric} geometric factorizations, {calibration} slope fits and {ranks} rank cases")
    print(f"Exhaustive agreement on {pairs} pair optima, {stars} star optima and {chain} anchor chains")
