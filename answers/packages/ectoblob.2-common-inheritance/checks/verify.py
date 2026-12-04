"""Replay exact inheritance moments, quartet witnesses and zero tree-edge rooting."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from quartet import anomaly_32, cut_signature, inheritance, quartet_cf


def gamma_at(value):
    return {"h":Q(value)}


def test_moments():
    checked = 0
    for rho, gamma, k in product((Q(0),Q(1,5),Q(2,3),Q(1)),
                                 (Q(0),Q(1,3),Q(6,7),Q(1)), range(5)):
        prob = [inheritance(i,k-i,gamma,rho) for i in range(k+1)]
        assert sum(comb(k,i)*p for i,p in enumerate(prob)) == 1
        assert all(0 <= p <= 1 for p in prob)
        if k == 2:
            assert prob[1] == (1-rho)*gamma*(1-gamma)
            assert prob[2] == (1-rho)*gamma*gamma+rho*gamma
        checked += 1
    return checked


def test_star():
    # Three descendant lineages enter node v before joining a root-side lineage.
    root = "r"
    parents = {"a":(("v",Q(1,2)),),"b":(("v",Q(1,2)),),"c":(("v",Q(1,2)),),
               "v":((root,Q(1,3)),),"d":((root,Q(1,4)),)}
    result = quartet_cf(tuple("abcdvr"),tuple("abcd"),parents,{},Q(2,3))
    assert result == (Q(1,3),)*3 and cut_signature(result) == "star"


def test_4blob():
    # Root trisects the entry vertex (third outgoing edge to leaf c).
    # Root's artificial zero-length binary resolution preserves the law.
    checked = 0
    for rho, alpha, beta in product((Q(0),Q(1,3),Q(9,10),Q(1)),
                                    (Q(1,2),Q(1)), (Q(2,3),Q(1))):
        parents = {"a":(("h",Q(1,2)),),"b":(("p",Q(1,2)),),"c":(("r",Q(1,2)),),
                   "d":(("q",Q(1,2)),),"h":(("p",alpha),("q",beta)),
                   "p":(("r",Q(2,5)),),"q":(("r",Q(3,7)),)}
        originals = [quartet_cf(tuple("abcdhpqr"),tuple("abcd"),parents,gamma_at(x),rho)
                     for x in (Q(0),Q(1),Q(2,7))]
        assert originals[0][2] > originals[0][0] == originals[0][1]
        assert originals[1][0] > originals[1][2] == originals[1][1]
        for i,j in combinations(range(3),2):
            assert any(cf[i] != cf[j] for cf in originals[:2])
        assert cut_signature(originals[2]) == "blob"
        binary = {**parents,"p":(("s",Q(2,5)),),"q":(("s",Q(3,7)),),
                  "s":(("r",Q(1)),)}
        assert quartet_cf(tuple("abcdhpqsr"),tuple("abcd"),binary,gamma_at(Q(2,7)),rho) == originals[2]
        checked += 1
    return checked


def test_anomaly():
    checked = 0
    for i in range(23):
        rho = Q(i,23)
        delta = 1-rho
        x = 1-delta/32
        for a,b in product((x,Q(1)),repeat=2):
            parents = {"a":(("u",Q(1,2)),),"b":(("u",Q(1,2)),),"u":(("h",x),),
                       "c":(("p",Q(1,2)),),"d":(("q",Q(1,2)),),
                       "h":(("p",a),("q",b)),"p":(("r",Q(2,3)),),"q":(("r",Q(3,4)),)}
            cf = quartet_cf(tuple("abdcuhpqr"),tuple("abcd"),parents,gamma_at(Q(1,2)),rho)
            assert cf[0] == anomaly_32(rho,x,a,b,Q(1,2))
            assert cf[1] == cf[2]
            assert cf[0] < Q(1,3) - delta/24
            assert cut_signature(cf) == 0
            common = quartet_cf(tuple("abdcuhpqr"),tuple("abcd"),parents,gamma_at(Q(1,2)),Q(1))
            assert common[0] > common[1] == common[2]
            checked += 1
    return checked


if __name__ == "__main__":
    moments = test_moments()
    test_star()
    faces = test_4blob()
    anomalies = test_anomaly()
    print(f"PASS: {moments} assignment laws, {faces} blob strata and zero-root resolutions, "
          f"{anomalies} exact anomalous and corresponding common-inheritance cases.")
