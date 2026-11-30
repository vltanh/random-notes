#!/usr/bin/env python3
"""Exact decoder for a fixed caterpillar backbone, using rational arithmetic.

Input: {"knots": [...], "profile": [...]}; entries are integers or rational
strings. Profile entries have the known base-leaf pendant lengths removed.
Output includes a minimum-site law and a dual certificate for its minimality.
"""
from fractions import Fraction as Q
import argparse
import json


def runs(mass):
    out, active = [], []
    for i, p in enumerate(mass):
        if p:
            active.append(i)
        elif active:
            out.append(active)
            active = []
    if active:
        out.append(active)
    return out


def profile(knots, atoms, stem):
    return [stem + sum(w * abs(z - t) for z, w in atoms) for t in knots]


def canonical(knots, values):
    if len(knots) < 2 or len(knots) != len(values):
        raise ValueError("At least two equally many knots and profile values are required")
    if any(b <= a for a, b in zip(knots, knots[1:])):
        raise ValueError("Knots must be strictly increasing")
    slope = [(b-a)/(v-u) for u,v,a,b in zip(knots,knots[1:],values,values[1:])]
    mass = [(1+slope[0])/2]
    mass += [(b-a)/2 for a,b in zip(slope,slope[1:])]
    mass += [(1-slope[-1])/2]
    stem = (values[0]+values[-1]-(knots[-1]-knots[0]))/2
    if any(p < 0 for p in mass):
        raise ValueError("No attachment law: slopes must be nondecreasing and in [-1,1]")
    if stem <= 0:
        raise ValueError("Strictly positive network edges require a positive mean off-backbone length")
    assert sum(mass) == 1
    return mass, stem


def realize(knots, mass):
    """Minimum strict-interior-site law; raises on isolated positive masses."""
    blocks = runs(mass)
    if any(len(b) == 1 for b in blocks):
        raise ValueError("No binary strict-interior realization: singleton positive-mass run")
    atoms, witness = [], []

    def pair(i, a, b):
        assert a > 0 and b > 0
        z = (a*knots[i]+b*knots[i+1])/(a+b)
        assert knots[i] < z < knots[i+1]
        atoms.append((z,a+b))

    for block in blocks:
        witness.extend(block[::2])
        if len(block) % 2 == 0:
            for i in block[::2]:
                pair(i,mass[i],mass[i+1])
        else:
            for i in block[:-3:2]:
                pair(i,mass[i],mass[i+1])
            i,j,k = block[-3:]
            pair(i,mass[i],mass[j]/2)
            pair(j,mass[j]/2,mass[k])
    assert len(atoms) == len(witness)
    assert all(b-a >= 2 for a,b in zip(witness,witness[1:]))
    return atoms, witness


def decoder(knots, values):
    mass, stem = canonical(knots, values)
    atoms, witness = realize(knots,mass)
    return {"canonical_masses":mass,"mean_off_backbone_length":stem,
            "atoms":atoms,"dual_knots":witness,
            "minimum_attachment_sites":len(atoms),
            "minimum_reticulations":len(atoms)-1}


def network(knots, atoms, stem):
    """Literal binary DAG realizing the decoded law, all edges positive.

    Edges are (parent, child, substitution length, inheritance probability).
    The path endpoints are base leaves; each interior knot has one side leaf.
    """
    atoms = sorted(atoms)
    k = len(atoms)
    if not k or stem <= 0:
        raise ValueError("Nonempty law and positive length required")
    edges = []

    def edge(a,b,length=Q(1),gamma=Q(1)):
        assert length > 0 and 0 < gamma <= 1
        edges.append((a,b,length,gamma))

    spine = sorted([(t,f"K{i}") for i,t in enumerate(knots)] +
                   [(z,f"S{i}") for i,(z,w) in enumerate(atoms)])
    root_pos = (spine[0][0]+spine[1][0])/2
    edge("root",spine[0][1],root_pos-spine[0][0])
    edge("root",spine[1][1],spine[1][0]-root_pos)
    for (x,a),(y,b) in zip(spine[1:],spine[2:]):
        edge(a,b,y-x)
    for i in range(1,len(knots)-1):
        edge(f"K{i}",f"a{i}")
    if k == 1:
        edge("S0","h",stem)
    else:
        eps = stem / (k+1)
        total = atoms[0][1] + atoms[1][1]
        edge("S0","R1",stem-(k-1)*eps,atoms[0][1]/total)
        edge("S1","R1",stem-(k-1)*eps,atoms[1][1]/total)
        for i in range(2,k):
            old, total = total, total+atoms[i][1]
            edge(f"R{i-1}",f"R{i}",eps,old/total)
            edge(f"S{i}",f"R{i}",stem-(k-i)*eps,atoms[i][1]/total)
        edge(f"R{k-1}","h",eps)
    return edges


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", help="JSON input path")
    args = ap.parse_args()
    data = json.load(open(args.input))
    result = decoder([Q(x) for x in data['knots']], [Q(x) for x in data['profile']])
    print(json.dumps(result,default=str,indent=2))


if __name__ == '__main__':
    main()
