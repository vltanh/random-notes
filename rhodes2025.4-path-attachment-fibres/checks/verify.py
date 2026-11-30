#!/usr/bin/env python3
"""Independent exact checks for the decoder, path covers, and literal networks."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import defaultdict, deque
import json
import random
from attachment import canonical, decoder, network, profile, realize, runs


def neighbours(edges):
    adj = defaultdict(list)
    for a,b,d,g in edges:
        adj[a].append((b,d)); adj[b].append((a,d))
    return adj


def distance(edges,a,b):
    adj=neighbours(edges); seen={a}; todo=[(a,Q(0))]
    while todo:
        u,d=todo.pop()
        if u==b:return d
        for v,w in adj[u]:
            if v not in seen:seen.add(v);todo.append((v,d+w))
    raise AssertionError((a,b))


def graph_check(knots,atoms,c):
    edges=network(knots,atoms,c);k=len(atoms)
    incoming=defaultdict(list);outgoing=defaultdict(list)
    vertices=set()
    for e in edges:
        a,b,d,g=e;incoming[b].append(e);outgoing[a].append(e)
        vertices.update((a,b));assert d>0 and 0<g<=1
    leaves={f'a{i}' for i in range(1,len(knots)-1)}|{'K0',f'K{len(knots)-1}','h'}
    base=lambda i: f'K{i}' if i in [0,len(knots)-1] else f'a{i}'
    pendant=lambda i: 0 if i in [0,len(knots)-1] else 1
    for v in vertices:
        di,do=len(incoming[v]),len(outgoing[v])
        assert (di,do)==((0,2) if v=='root' else
                        (1,0) if v in leaves else
                        (2,1) if v.startswith('R') else (1,2)),(v,di,do)
    deg={v:len(incoming[v]) for v in vertices};todo=['root'];visited=[]
    while todo:
        u=todo.pop();visited.append(u)
        for a,b,d,g in outgoing[u]:
            deg[b]-=1
            if deg[b]==0:todo.append(b)
    assert len(visited)==len(vertices)
    assert sum(len(incoming[v])==2 for v in vertices)==k-1
    retics=[v for v in vertices if len(incoming[v])==2]
    expected={a:Q(0) for a in leaves if a!='h'};total=Q(0)
    for choices in product((0,1),repeat=len(retics)):
        removed=set();prob=Q(1)
        for v,ch in zip(retics,choices):
            kept=incoming[v][ch];gone=incoming[v][1-ch]
            prob*=kept[3];removed.add((gone[0],gone[1]))
        tree=[e for e in edges if (e[0],e[1]) not in removed]
        total+=prob
        for a in expected:expected[a]+=prob*distance(tree,'h',a)
        for i,j in combinations(range(len(knots)),2):
            assert distance(tree,base(i),base(j))==abs(knots[i]-knots[j])+pendant(i)+pendant(j)
    assert total==1
    f=profile(knots,atoms,c)
    for i in range(len(knots)):assert expected[base(i)]==f[i]+pendant(i)
    # Removing all bridges leaves exactly one nontrivial component if k>1.
    cyclic=[]
    for i,e in enumerate(edges):
        adj=neighbours(edges[:i]+edges[i+1:]);seen={e[0]};todo=[e[0]]
        while todo:
            for v,d in adj[todo.pop()]:
                if v not in seen:seen.add(v);todo.append(v)
        if e[1] in seen:cyclic.append(e)
    if k==1:assert not cyclic
    else:
        adj=neighbours(cyclic);seen={cyclic[0][0]};todo=list(seen)
        while todo:
            for v,d in adj[todo.pop()]:
                if v not in seen:seen.add(v);todo.append(v)
        assert seen==set(adj)
    return 2**len(retics)


def brute_min(mask):
    n=len(mask)-1
    best=None
    for bits in product((0,1),repeat=n):
        union=[False]*(n+1)
        for i,x in enumerate(bits):
            if x:union[i]=union[i+1]=True
        if union==list(mask):best=sum(bits) if best is None else min(best,sum(bits))
    return best


def main():
    rng=random.Random(20261129)
    masks=0;feasible=0;graphs=0;switchings=0;fibres=0
    for n in range(1,8):
        knots=[Q(i*i+i,2) for i in range(n+1)]
        for mask in product((False,True),repeat=n+1):
            if not any(mask):continue
            masks+=1
            pp=[Q(rng.randint(1,9)) if v else Q(0) for v in mask]
            ss=sum(pp);p=[v/ss for v in pp]
            minimum=brute_min(mask)
            if any(len(b)==1 for b in runs(p)):
                assert minimum is None
                try:realize(knots,p)
                except ValueError:pass
                else:raise AssertionError('isolated positive knot accepted')
                continue
            feasible+=1
            atoms,W=realize(knots,p)
            assert len(atoms)==minimum==sum((len(b)+1)//2 for b in runs(p))
            assert all(b-a>=2 for a,b in zip(W,W[1:]))
            c=Q(7,3)
            f=profile(knots,atoms,c)
            assert canonical(knots,f)==(p,c)
            assert decoder(knots,f)['minimum_reticulations']==minimum-1
            if graphs<30 and n>=2:
                switchings+=graph_check(knots,atoms,c);graphs+=1
    for k in range(1,9):
        knots=[Q(i) for i in range(2*k)]
        p=[Q(i+1,k*(2*k+1)) for i in range(2*k)]
        atoms,W=realize(knots,p)
        assert len(atoms)==k
        switchings+=graph_check(knots,atoms,Q(5,7));graphs+=1
    # Distinct laws in the same fibre: replace any one interior atom by two
    # nearby atoms in its same gap while preserving total weight and mean.
    for n in [2,3,5,8,13,21]:
        knots=[Q(i*i+i,2) for i in range(n+1)]
        for rep in range(10):
            atoms=[]
            for i in range(n):
                atoms.append(((2*knots[i]+knots[i+1])/3,Q(i+1)))
            total=sum(w for z,w in atoms);atoms=[(z,w/total) for z,w in atoms]
            old=profile(knots,atoms,Q(1))
            j=rep%n;z,w=atoms[j];delta=min(z-knots[j],knots[j+1]-z)/3
            modified=atoms[:j]+[(z-delta,w/2),(z+delta,w/2)]+atoms[j+1:]
            assert profile(knots,modified,Q(1))==old
            fibres+=1
    print(json.dumps({'nonempty_support_masks':masks,'feasible_support_masks':feasible,
        'literal_binary_networks':graphs,'full_switchings':switchings,
        'distinct_same_profile_laws':fibres,'result':'all exact checks passed'},indent=2))


if __name__=='__main__':main()
