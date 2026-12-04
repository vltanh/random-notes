"""Regenerate trial vectors. verify.py checks them without floating point."""
from fractions import Fraction as Q
from pathlib import Path
import json
import mpmath as mp
from verify import matrix, cyclic_order, wedge

mp.mp.dps = 85
def as_mp(q):
    return mp.mpf(q.numerator) / q.denominator

def certificate(name, gamma, survivals, reported_order, wedge_range):
    F = matrix(gamma, survivals)
    n = len(F)
    values, vectors = mp.eigsy(mp.matrix([[as_mp(q) for q in row] for row in F]))
    columns = [[mp.nstr(vectors[i, j], 58) for i in range(n)] for j in (n-2, n-3)]
    points = list(zip(*[[Q(z) for z in col] for col in columns]))
    return dict(name=name, gamma=str(gamma), survivals=list(map(str, survivals)),
                reported_order=reported_order, oriented_order=cyclic_order(points),
                radius="1e-52", error="1e-44", last_true_wedge=wedge_range,
                eigenvalues=[mp.nstr(values[k], 58) for k in (n-2,n-3,n-4)],
                vectors=columns)

cases = [certificate("Five-component binary64 replay", 1-Q(1,10**6),
                     [Q(1,10),1-Q(1,10**8),1-Q(1,10**13)],
                     list(range(5)), ["0.00000000000144","0.00000000000145"])]
for n in (19,20):
    p = [Q(1,10**5) if i in {n-8,n-6,n-3} else 1-Q(1,10**6)
         for i in range(n-2)]
    order = list(range(n)) if n == 19 else list(range(17)) + [19,17,18]
    bounds = ["0.000000180","0.000000181"] if n == 19 else ["-0.0000000540","-0.0000000539"]
    cases.append(certificate(f"{n}-component boundary pattern", 1-Q(1,5000), p, order, bounds))
Path(__file__).with_name("certificates.json").write_text(json.dumps(cases, indent=2)+"\n")
