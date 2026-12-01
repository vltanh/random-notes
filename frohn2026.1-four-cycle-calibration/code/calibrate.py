#!/usr/bin/env python3
"""Exact four-taxon source-rule audit and one-sided cycle calibration."""
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
import argparse,json
PAIRS=list(combinations(range(4),2))
SPLITS=['01|23','03|12','02|13']

def kernel(theta,x,y,q=2):
    return (1+(q-1)*theta)/q if x==y else (1-theta)/q

def network_law(a,b,c,d,g,p,q=2):
    """Two literal displayed path laws, with end vertices exactly marginalized."""
    if any(not 0<=v<=1 for v in [a,b,c,d,g,*p]):raise ValueError('Parameters must lie in [0,1].')
    out={}
    for s in product(range(q),repeat=4):
        t1=sum((F(1,q)*kernel(b,u,v,q)*kernel(a*p[0],u,s[0],q)*kernel(p[1],u,s[1],q)*
                kernel(p[2],v,s[2],q)*kernel(c*p[3],v,s[3],q)
                for u,v in product(range(q),repeat=2)),F(0))
        t2=sum((F(1,q)*kernel(a,u,v,q)*kernel(p[0],u,s[0],q)*kernel(d*p[3],u,s[3],q)*
                kernel(p[1],v,s[1],q)*kernel(b*p[2],v,s[2],q)
                for u,v in product(range(q),repeat=2)),F(0))
        out[s]=g*t1+(1-g)*t2
    return out

def correlations(law,projection=lambda x:x):
    return [sum((v if projection(s[i])==projection(s[j]) else -v for s,v in law.items()),F(0))
            for i,j in PAIRS]

def formula(a,b,c,d,g,p):
    r=[p[0]*p[1]*a,p[0]*p[2]*a*b,p[0]*p[3]*(g*a*b*c+(1-g)*d),
       p[1]*p[2]*b,p[1]*p[3]*(g*b*c+(1-g)*a*d),p[2]*p[3]*(g*c+(1-g)*a*b*d)]
    return r

def products(r):return [r[0]*r[5],r[2]*r[3],r[1]*r[4]]

def fourth_moment(law,projection=lambda x:x):
    return sum((v if sum(map(projection,s))%2==0 else -v for s,v in law.items()),F(0))

def classify(r,eta=None,moment=None):
    w=products(r);order=sorted(range(3),key=lambda i:w[i]);lo,mid,hi=[w[i] for i in order]
    if min(r)<=0:source={'call':'undefined: nonpositive correlation makes the source log undefined'}
    elif mid*mid==lo*hi:source={'call':'all_three_trivial_profiles','profiles':SPLITS}
    elif mid*mid<lo*hi:source={'call':'tree','profile':SPLITS[order[2]]}
    else:source={'call':'cycle','excluded_pairing':SPLITS[order[0]]}
    result={'pair_order':[str(i)+str(j) for i,j in PAIRS],'correlations':list(map(str,r)),
            'product_order':SPLITS,'products':list(map(str,w)),'source_algorithm2':source,
            'empirical_minor_product_gap':str(mid-lo)}
    if eta is not None:
        if eta<0:raise ValueError('eta must be nonnegative.')
        positive=mid-lo>8*eta
        result['calibration']={'eta':str(eta),'threshold':str(8*eta),
          'call':'cycle_certificate' if positive else 'inconclusive',
          'excluded_pairing':SPLITS[order[0]] if positive else None,
          'scope':'ordinary quartet tree or one positive four-cycle; six Hamming errors <= eta',
          'tail_bound':'12*exp(-2*k*eta^2) for iid sites; choose one DNA projection in advance'}
        if moment is not None:
            parity=moment-max(w)>6*eta
            result['parity_calibration']={'fourth_sign_moment':str(moment),
              'score':str(moment-max(w)),'threshold':str(6*eta),
              'call':'cycle_certificate' if parity else 'inconclusive',
              'excluded_pairing':SPLITS[order[0]] if parity and positive else None,
              'pairing_status':'certified' if parity and positive else 'inconclusive',
              'scope':'ordinary quartet tree, triangle with a two-leaf hybrid-descendant cherry, or positive four-cycle; six Hamming and one odd-parity frequency errors <= eta',
              'tail_bound':'14*exp(-2*k*eta^2) for iid sites; choose one DNA projection in advance'}
    return result

def alignment(path,partition):
    seq=[]
    for line in Path(path).read_text().splitlines():
        line=line.strip()
        if not line:continue
        if line.startswith('>'):seq.append('')
        elif not seq:raise ValueError('FASTA sequence before header.')
        else:seq[-1]+=line.upper()
    if len(seq)!=4 or not seq[0] or len({len(s) for s in seq})!=1:raise ValueError('Exactly four equal-length nonempty sequences required.')
    alphabet=set(''.join(seq))
    if alphabet<=set('01'):projection=lambda c:int(c)
    elif alphabet<=set('ACGT'):
        if partition not in ['AG','AC','AT']:raise ValueError('Use a fixed AG, AC, or AT binary partition.')
        projection=lambda c:int(c not in partition)
    else:raise ValueError('Use fully observed binary or DNA states, with no gaps.')
    k=len(seq[0]);r=[]
    for i,j in PAIRS:
        r.append(F(sum(1 if projection(a)==projection(b) else -1 for a,b in zip(seq[i],seq[j])),k))
    moment=F(sum(1 if sum(projection(c) for c in site)%2==0 else -1
                 for site in zip(*seq)),k)
    return r,k,moment

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    choice=parser.add_mutually_exclusive_group(required=True)
    choice.add_argument('--witness',action='store_true')
    choice.add_argument('--fasta')
    choice.add_argument('--cfn',nargs=9,metavar=('A','B','C','D','GAMMA','P0','P1','P2','P3'))
    parser.add_argument('--partition',default='AG',choices=['AG','AC','AT'])
    parser.add_argument('--eta',type=F)
    args=parser.parse_args()
    if args.fasta:r,k,moment=alignment(args.fasta,args.partition)
    else:
        vals=[F(1,2)]*4+[F(1,10)]+[F(1,2)]*4 if args.witness else list(map(F,args.cfn))
        law=network_law(*vals[:5],vals[5:]);r=correlations(law);k=None;moment=fourth_moment(law)
    result=classify(r,args.eta,moment)
    if k is not None:result['sites']=k;result['fixed_partition']=args.partition
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
