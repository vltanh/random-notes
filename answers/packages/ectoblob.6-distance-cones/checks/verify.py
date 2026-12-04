"""Exact cone and rational matrix checks with synthetic distance examples."""

from fractions import Fraction as Q
from itertools import product
from math import exp, log
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from distance_tests import (_determinant_and_inverse, bounded_score, cone_distance,
                            effective_size, logdet_contrasts, logdet_score, median_score)


def check_projection():
    checks = 0
    for x,y,gap in product(range(-4,6),range(-4,6),range(4)):
        d = cone_distance((Q(x),Q(y)),Q(gap))
        closest = max(Q(gap),Q(x+y,2))
        assert d == max(abs(x-closest),abs(y-closest))
        brute = min(max(abs(Q(i,4)-x),abs(Q(i,4)-y))
                    for i in range(4*gap,41))
        assert d == brute
        checks += 1
    return checks


def table(signal):
    return (((1+signal)/4,(1-signal)/4),((1-signal)/4,(1+signal)/4))


def check_matrix_bound():
    count = 0
    for x,y in product((Q(1,8),Q(1,4),Q(3,5),Q(4,5)), repeat=2):
        observed = table(x)
        actual = table(y)
        determinant,inverse = _determinant_and_inverse(observed)
        det_true,_ = _determinant_and_inverse(actual)
        assert determinant == x/4 and det_true == y/4
        assert all(sum(observed[i][l]*inverse[l][j] for l in range(2)) == (i==j)
                   for i,j in product(range(2),repeat=2))
        _,sigma = logdet_contrasts((observed,)*6)
        delta = max(abs(observed[i][j]-actual[i][j]) for i,j in product(range(2),repeat=2))
        ratio = 2*delta/sigma
        if ratio < 1:
            assert abs(log(float(det_true/determinant)))/2 <= -log(1-float(ratio))+1e-12
            count += 1
    return count


def check_scores():
    a,b,c = Q(3,4),Q(1,2),Q(1,4)
    cut = (table(a),table(a),table(b),table(b),table(b),table(b))
    star = (table(b),)*6
    blob = (table(a),table(a),table(b),table(b),table(c),table(c))
    assert logdet_score(cut,10**6,gap=Q(1,10)) == 1
    assert logdet_score(star,10**6) == 1
    assert logdet_score(cut,10**6,gap=None) < 1e-10
    assert logdet_score(star,10**6,gap=Q(1,10)) < 1e-6
    assert logdet_score(blob,10**6,gap=Q(1,10)) < 1e-10
    assert logdet_score((table(Q(0)),)*6,10**6,gap=None) == 1
    assert effective_size([2,2,4]) == Q(8,3)
    assert effective_size([3,3,3,3]) == 4

    resolved = (Q(1),Q(1),Q(2),Q(2),Q(2),Q(2))
    assert bounded_score((resolved,)*2000,2,gap=Q(1,4)) == 1
    assert bounded_score((resolved,)*2000,2,gap=None) < 1e-20
    assert median_score(((2,4,4),)*4500,45,(1,1),gap=Q(1,2)) == 1
    assert median_score(((2,4,4),)*4500,45,(1,1)) < 1e-20

    # Same fully specified population distance vector fits an unresolved
    # quartet and a rooted three-ingoup structure with reversed cut signal.
    # The arithmetic is just the outgroup graft in the paper.
    assert cone_distance((Q(-1,2),Q(-1,2)),Q(0)) == Q(1,2)
    assert cone_distance((0,0),Q(1,3)) == Q(1,3)


if __name__ == "__main__":
    count = check_projection()
    matrices = check_matrix_bound()
    check_scores()
    print(f"PASS: {count} exact cone projections, {matrices} checked determinant bounds, "
          "and bounded, median and log-det score fixtures.")
