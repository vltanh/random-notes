"""Exact independent evaluation of displayed mixtures and taxon F decoding."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from random import Random
from taxon_splits import decode_f, distance_from_f, incremental_splits, isolation


def pair_major(pair, selected, masks):
    for mask,epsilon in masks.items():
        left = mask & selected
        if len(left) == 2 and pair in (left, selected-left):
            yield epsilon


def forward(n, trees):
    F = [[Q(0) for _ in range(n)] for _ in range(n)]
    for q in combinations(range(n),4):
        Qset = frozenset(q)
        for w,masks in trees:
            for i,j in combinations(q,2):
                edge_path = list(pair_major(frozenset((i,j)),Qset,masks))
                minor_path = [eps for side,eps in masks.items() if len(Qset&side) == 2]
                z = prod(1-eps for eps in minor_path)/3 if minor_path else Q(1,3)
                # At least one edge witnesses the same major split at positive length.
                p = 1-2*z if edge_path else z
                F[i][j] += w*p
                F[j][i] += w*p
    assert all(sum(row) == comb(n-1,3) for row in F)
    return F


def template(n, trees):
    b = comb(n-2,2)
    offset = [Q(5*b,6)]*n
    split_weights = {}
    strength = Q((n-1)*(n-2),6)
    for w,masks in trees:
        for side,c in masks.items():
            eps = w*c
            split_weights[side] = split_weights.get(side,Q(0)) + strength*eps
            for i in range(n):
                other_size = n-len(side) if i in side else len(side)
                offset[i] -= Q(comb(other_size,2),3)*eps
    D = [[0 if i==j else offset[i]+offset[j]+sum(
        weight for mask,weight in split_weights.items() if (i in mask) != (j in mask)
    ) for j in range(n)] for i in range(n)]
    return D, split_weights


def displayed_splits(n, edges, epsilon):
    adj = {u:set() for e in edges for u in e}
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    splits = {}
    labels = frozenset(range(n))
    for a,b in edges:
        visited = {a,b}
        stack = [a]
        L = set()
        while stack:
            here = stack.pop()
            if here in labels:
                L.add(here)
            fresh = adj[here] - visited
            stack.extend(fresh)
            visited.update(fresh)
        if not 1 < len(L) < n-1:
            continue
        side = labels-L if 0 in L else frozenset(L)
        splits[side] = 1 - (1-epsilon)*(1-splits.get(side,Q(0)))
    return splits


def make_network(lengths, extra, epsilon):
    """Chains of cycles with leaf blocks, or the single-cycle fixture."""
    edges = []
    cycles = []
    # Allow more than one taxon in a nonhybrid component.
    attachment_edges = []
    next_leaf = 0
    next_vertex = 100
    for length in lengths:
        cyc = list(range(next_vertex, next_vertex+length))
        next_vertex += length
        cycles.append(cyc)
        edges.extend((c,cyc[(i+1)%length]) for i,c in enumerate(cyc))
    for i in range(len(cycles)-1):
        linkage = (cycles[i][-1], cycles[i+1][1])
        edges.append(linkage)
        attachment_edges.extend(linkage)
    for cyc in cycles:
        for j,v in enumerate(cyc):
            if v in attachment_edges:
                continue
            if j==2 and extra:
                edges.extend(((v,next_vertex),(next_vertex,next_leaf),
                              (next_vertex,next_leaf+1)))
                next_vertex += 1
                next_leaf += 2
            else:
                edges.append((v,next_leaf))
                next_leaf += 1
    pair_edges = [((cyc[0],cyc[1]),(cyc[-1],cyc[0])) for cyc in cycles]
    choices = [Q(2+i,5+i) for i in range(len(cycles))]
    trees = []
    for selected in product((0,1), repeat=len(cycles)):
        keep = set(edges) - {pair_edges[i][j] for i,j in enumerate(selected)}
        w = prod(choices[i] if j==0 else 1-choices[i] for i,j in enumerate(selected))
        trees.append((w, displayed_splits(next_leaf,keep,epsilon)))
    return next_leaf, cycles, edges, trees


def real_groups(n, cyc, edges):
    cut = {frozenset((v,cyc[(i+1)%len(cyc)])) for i,v in enumerate(cyc)}
    graph = {z:set() for e in edges for z in e}
    for a,b in edges:
        if frozenset((a,b)) not in cut:
            graph[a].add(b)
            graph[b].add(a)
    result = []
    for v in cyc:
        stack,visited = [v],{v}
        while stack:
            x = stack.pop()
            new = graph[x]-visited
            stack.extend(new)
            visited.update(new)
        result.append(frozenset(i for i in visited if i<n))
    return tuple(result)


def canonical(order):
    smallest = min(order, key=min)
    i = order.index(smallest)
    seq = tuple(order[i:]+order[:i])
    return tuple(map(min,min(seq, seq[:1]+seq[:0:-1],key=lambda x: tuple(map(min,x)))))


def verify():
    for lengths,extra in (((4,),False),((5,),False),((6,),True),((5,6),False),
                          ((4,4),True),((5,5,5),False)):
        n, cycles, graph, trees = make_network(lengths,extra,Q(1,10**6))
        D = distance_from_f(forward(n,trees))
        approximation,weights = template(n,trees)
        error = max(abs(D[i][j]-approximation[i][j]) for i,j in combinations(range(n),2))
        τ = max(sum(s.values()) for _,s in trees)
        assert error <= Q(comb(n-2,2),3)*τ**2
        threshold = 2 * Q(comb(n-2,2),3)*τ**2
        assert min(weights.values()) > 2*threshold
        splits = incremental_splits(D,threshold)
        assert {side for side in splits if 1 < len(side) < n-1} == weights.keys()
        for side,w in splits.items():
            assert w == isolation(D,side,set(range(n)) - side)
        cuts, inferred = decode_f(forward(n,trees),threshold)
        common = set.intersection(*(set(x) for _,x in trees))
        assert cuts == common
        observed = {(canonical(cyc), h) for cyc,h in inferred}
        expected = set()
        for cyc in cycles:
            groups = real_groups(n,cyc,graph)
            expected.add((canonical(groups),groups[0] if len(cyc)>4 else None))
        assert observed == expected
        print(f"Exact F recovery on {n} taxa with cycles {lengths}: {len(weights)} splits")

    rng = Random(1778)
    for n in range(4, 8):
        for _ in range(20):
            D = [[Q(0) for _ in range(n)] for _ in range(n)]
            for i,j in combinations(range(n),2):
                D[i][j] = D[j][i] = Q(rng.randrange(10,21),10)
            full = set(range(n))
            all_heavy = {}
            threshold = Q(rng.randrange(0,4),10)
            for k in range(1,n):
                for side in combinations(range(1,n),k):
                    S = frozenset(side)
                    w = isolation(D,S,full-S)
                    if w>threshold:
                        all_heavy[S]=w
            assert incremental_splits(D,threshold) == all_heavy
    print("Verified 80 incremental versus exhaustive decompositions.")


if __name__ == "__main__":
    verify()
