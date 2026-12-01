#!/usr/bin/env python3
"""Independent exact site laws, phase classification and calibrated error checks."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'code'))
from calibrate import network_law,correlations,formula,products,classify
count=0;phase=0
for a,b,g in product([F(1,3),F(1,2),F(2,3)],[F(1,4),F(3,4)],[F(1,10),F(1,2),F(4,5)]):
    c=F(2,5);d=F(3,5);p=[F(1,2),F(2,3),F(3,4),F(4,5)]
    law=network_law(a,b,c,d,g,p)
    assert min(law.values())>=0 and sum(law.values())==1
    r=correlations(law);assert r==formula(a,b,c,d,g,p)
    X,Y,Z=products(r);assert Z<X and Z<Y
    predicted=(Y*Z<X*X and X*Z<Y*Y)
    assert (classify(r)['source_algorithm2']['call']=='cycle')==predicted
    count+=1
for q,r,g in product([F(1,5),F(1,3),F(1,2),F(4,5)],[F(1,4),F(2,3)],
                     [F(1,20),F(1,10),F(1,4),F(1,3),F(1,2)]):
    H=g*g*(1-q*q)+q*q*(3*g-1)
    w=formula(q,q,r,r,g,[F(1,2)]*4);out=classify(w)['source_algorithm2']['call']
    assert out==('cycle' if H>0 else 'tree' if H<0 else 'all_three_trivial_profiles')
    phase+=1
witness=network_law(F(1,2),F(1,2),F(1,2),F(1,2),F(1,10),[F(1,2)]*4)
r=correlations(witness)
assert r==[F(1,8),F(1,16),F(37,320),F(1,8),F(1,16),F(13,320)]
assert products(r)==[F(13,2560),F(37,2560),F(10,2560)]
assert classify(r)['source_algorithm2']=={'call':'tree','profile':'03|12'}
assert classify(r,F(1,10000))['calibration']['call']=='cycle_certificate'
# Entire four-state site-law projection, checked independently for the witness.
jc=network_law(F(1,2),F(1,2),F(1,2),F(1,2),F(1,10),[F(1,2)]*4,q=4)
assert sum(jc.values())==1 and min(jc.values())>=0
projected={s:F(0) for s in product(range(2),repeat=4)}
for s,w in jc.items():projected[tuple(int(t>=2) for t in s)]+=w
assert projected==witness
jc_cor=[]
for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]:
    mismatch=sum(w for s,w in jc.items() if s[i]!=s[j])
    jc_cor.append(1-F(4,3)*mismatch)
assert jc_cor==r
# General local deterministic error bounds, including negative empirical correlations.
perturbations=0
eta=F(1,1000)
for signs in product([-1,0,1],repeat=6):
    estimated=[a+2*eta*t for a,t in zip(r,signs)]
    assert all(abs(a)<=1 for a in estimated)
    p0,p1=products(r),products(estimated)
    assert all(abs(a-b)<=4*eta for a,b in zip(p0,p1))
    gap0=sorted(p0)[1]-min(p0);gap1=sorted(p1)[1]-min(p1)
    assert abs(gap0-gap1)<=8*eta
    if gap1>8*eta:assert gap0>0
    if gap0>16*eta:assert gap1>8*eta
    perturbations+=1
result={'literal_CFN_laws':count,'symmetric_phase_cases':phase,'literal_JC_laws':1,
        'full_JC_projection_matches_CFN':True,'perturbation_cases':perturbations,
        'witness':classify(r,F(1,10000)),'lean_compiled':False}
(ROOT/'checks/results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='witness'}))
