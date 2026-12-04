"""Independent exact native constraints and cherry expansion checks."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from cherry_reuse import (NativePoint, balanced_warm_start, bme_value, can_stop,
                          carried_lower_bound, expand, parent_map, pullback_cut,
                          reduce_dissimilarity, square_matrix)


def psd(matrix):
    """Exact recursive PSD test by a positive diagonal pivot."""
    n = len(matrix)
    if not n:
        return True
    if any(matrix[i][i] < 0 for i in range(n)):
        return False
    if any(matrix[i][i]==0 and any(matrix[i]) for i in range(n)):
        return False
    p = next((i for i in range(n) if matrix[i][i] > 0),None)
    if p is None:
        return True
    rest = [i for i in range(n) if i!=p]
    return psd([[matrix[i][j]-matrix[i][p]*matrix[p][j]/matrix[p][p]
                 for j in rest] for i in rest])


def native_feasible(point, depth_limits=None):
    """Independently check Skums (9)–(31) and optional variable box bounds."""
    n,cap = point.order,point.cap
    assert all(len(row)==cap and sum(row)==1 and min(row)>=0
               for row in point.probabilities)
    if depth_limits is None:
        depth_limits = [cap]*n
    for row,depth in zip(point.probabilities,depth_limits):
        assert not any(row[depth:])
    q,z,s = point.moments(0)
    low = [F(1,2**d) for d in depth_limits]
    high = F(1,2)
    assert sum(z)==1
    Z = point.levels[0]
    assert psd(((F(1),)+z,)+tuple((z[i],)+row for i,row in enumerate(Z)))
    for k,Y in enumerate(point.levels):
        qk,zk,sk = point.moments(k)
        assert all(Y[i][j]==Y[j][i] for i in range(n) for j in range(n))
        assert psd(Y)
        for i in range(n):
            assert sum(Y[i]) == F(1,2**k)*zk[i]
            assert Y[i][i] == sk[i]
            assert zk[i]**2 <= qk[i]*sk[i]
            for j in range(n):
                assert 0<=Y[i][j]<=Z[i][j]<=min(z[i],z[j])
                if k<cap:
                    assert point.levels[k+1][i][j]<=Y[i][j]
                if i!=j:
                    assert low[i]*z[j]+low[j]*z[i]-low[i]*low[j]<=Z[i][j]
                    assert high*(z[i]+z[j])-high**2<=Z[i][j]
                    assert Z[i][j]<=high*z[i]+low[i]*z[j]-high*low[i]
                    assert Z[i][j]<=low[j]*z[i]+high*z[j]-low[j]*high


def clade_depths(tree, level=0):
    if isinstance(tree,int):
        return {tree:level}, {(tree,):level}
    a,u = clade_depths(tree[0],level+1)
    b,v = clade_depths(tree[1],level+1)
    leaves = a | b
    return leaves,u | v | {tuple(sorted(leaves)):level}


def exact_point(tree,cap):
    depths,clades = clade_depths(tree)
    n = len(depths)
    probabilities = tuple(tuple(F(depths[i]==d) for d in range(1,cap+1)) for i in range(n))
    deepest_common = square_matrix(n,lambda i,j:max(
        d for clade,d in clades.items() if i in clade and j in clade))
    levels = tuple(square_matrix(n,lambda i,j:
                   F(deepest_common[i][j]>=k,2**(depths[i]+depths[j])))
                   for k in range(cap+1))
    return NativePoint(probabilities,levels)


def expand_tree(tree,groups):
    if isinstance(tree,int):
        group = groups[tree]
        return group[0] if len(group)==1 else group
    return tuple(expand_tree(child,groups) for child in tree)


@lru_cache(maxsize=None)
def all_trees(taxa):
    if len(taxa)==1:
        return (next(iter(taxa)),)
    first,*rest = sorted(taxa)
    return tuple((a,b) for k in range(len(rest)) for labels in combinations(rest,k)
                 for left in (frozenset((first,*labels)),)
                 for a in all_trees(left) for b in all_trees(taxa-left))


def average(points):
    n,cap = points[0].order,points[0].cap
    r = len(points)
    probabilities = tuple(tuple(sum(y.probabilities[i][k] for y in points)/r
                                for k in range(cap)) for i in range(n))
    levels = tuple(square_matrix(n,lambda i,j:sum(y.levels[k][i][j] for y in points)/r)
                   for k in range(cap+1))
    return NativePoint(probabilities,levels)


def test_lifts(stats):
    rng = Random(103298591)
    for m in range(2,7):
        topologies = all_trees(frozenset(range(m)))
        for _ in range(20):
            expanded = {i for i in range(m) if rng.randrange(2)}
            if not expanded:
                expanded.add(0)
            n = m+len(expanded)
            leaves = list(range(n))
            rng.shuffle(leaves)
            groups = [tuple(leaves.pop() for _ in range(1+(i in expanded))) for i in range(m)]
            # Exact points are checked against direct branch expansion. The
            # SDP lift is separately checked on their fractional centroid.
            selected = rng.choices(topologies,k=3)
            depth = max(max(clade_depths(tree)[0].values()) for tree in selected)
            cap = depth+1
            oldD = [[F(0)]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                oldD[i][j] = oldD[j][i] = F(rng.randrange(1,16),3)
            newD,c = reduce_dissimilarity(oldD,groups)
            for reduced_cap in (depth,cap):
                points = [exact_point(tree,reduced_cap) for tree in selected]
                lifted = [exact_point(expand_tree(tree,groups),cap) for tree in selected]
                for a,b in zip(points,lifted):
                    assert expand(a,groups,cap)==b
                    stats["direct_tree_expansions"] += 1
                point = average(points)
                limits = [min(reduced_cap,cap-1) if j in expanded else reduced_cap
                          for j in range(m)]
                native_feasible(point,limits)
                large = expand(point,groups,cap)
                native_feasible(large)
                assert large==average(lifted)
                for unrooted in (False,True):
                    assert bme_value(large,oldD,unrooted)==c+bme_value(point,newD,unrooted)
                    stats["exact_objective_transfers"] += 1

                for k in range(cap+1):
                    a = square_matrix(n,lambda i,j:F(rng.randrange(-3,4)))
                    mat,diag = pullback_cut(a,groups)
                    old = sum(a[i][j]*large.levels[k][i][j] for i in range(n) for j in range(n))
                    base = point.levels[k] if k<=point.cap else square_matrix(m,lambda i,j:0)
                    new = sum(mat[i][j]*base[i][j] for i in range(m) for j in range(m))
                    new += sum(diag[i]*(point.moments(max(k-1,0))[2][i]-point.moments(k)[2][i])
                               for i in range(m))
                    assert old==new
                    stats["exact_pulled_back_cuts"] += 1


def balanced_point(normalized):
    n = len(normalized[0])
    cap = len(normalized)-1
    p = tuple((F(0),)*(cap-1)+(F(1),) for _ in range(n))
    return NativePoint(p,tuple(square_matrix(n,lambda i,j:F(mat[i][j],n*n))
                               for mat in normalized))


def child_matrix(point,k):
    coarse = point.levels[k]
    fine = point.levels[k+1]
    return square_matrix(point.order,lambda i,j:2*fine[i][j]-coarse[i][j]+
                         (coarse[i][i]-fine[i][i] if i==j else 0))


def matching(point):
    cap = point.cap
    return square_matrix(point.order,lambda i,j:4**cap*(
        point.levels[cap-1][i][j]-point.levels[cap][i][j]) if i!=j else 0)


def test_fractional_certificates(stats):
    # This cap-three native point violates the full-depth matching
    # inequality on the first three taxa, so it is not a tree mixture.
    n = 8
    def blocks(a,b,c):
        return square_matrix(n,lambda i,j:F(1) if i==j else
                             a if i<3 and j<3 else b if i>=3 and j>=3 else c)
    data = (square_matrix(n,lambda i,j:F(1)), blocks(F(1),F(3,5),F(1,5)),
            blocks(F(1,2),F(1,4),F(0)),square_matrix(n,lambda i,j:F(i==j)))
    point = balanced_point(data)
    native_feasible(point)
    assert sum(matching(point)[i][j] for i,j in combinations(range(3),2))==F(3,2)
    for expanded in ({0}, {0,3,6}, set(range(n))):
        groups = []
        location = 0
        for i in range(n):
            group = (location,location+1) if i in expanded else (location,)
            groups.append(group)
            location += len(group)
        lifted = expand(point,groups,4)
        native_feasible(lifted)
        parents,weights = parent_map(groups)
        for k in range(4):
            old_h = child_matrix(point,k) if k<point.cap else square_matrix(n,lambda i,j:0)
            h = child_matrix(lifted,k)
            delta = tuple(a-b for a,b in zip(point.moments(k)[2],point.moments(k+1)[2]))
            for i in range(lifted.order):
                for j in range(lifted.order):
                    p,q = parents[i],parents[j]
                    expected = weights[i]*weights[j]*old_h[p][q]
                    if p==q and p in expanded:
                        expected += (1 if i==j else -1)*delta[p]/4
                    assert h[i][j]==expected
            stats["cross_level_cut_transfers"] += 1

        lifted_matching = matching(lifted)
        for i in range(lifted.order):
            for j in range(lifted.order):
                assert lifted_matching[i][j]==int(i!=j and parents[i]==parents[j])
        stats["fractional_native_lifts"] += 1
        stats["matching_cut_transfers"] += 1


def test_warm_starts(stats):
    rng = Random(1885)
    for n in (4,8,16):
        cap = n.bit_length()-1
        for _ in range(15):
            permutations = [rng.sample(range(n),n) for _ in range(4)]
            levels = []
            for k in range(cap+1):
                block = n>>k
                levels.append(square_matrix(n,lambda i,j:F(
                    sum(perm[i]//block==perm[j]//block for perm in permutations),
                    len(permutations))))
            order = rng.sample(range(n),n)
            groups = [tuple(order[i:i+2]) for i in range(0,n,2)]
            native_feasible(balanced_point(levels))
            warm,lam = balanced_warm_start(levels,groups)
            assert F(1,5)<=lam<=1
            native_feasible(balanced_point(warm))
            stats["feasible_fractional_warm_starts"] += 1

            old = expand(balanced_point(warm),groups,cap)
            scaled = tuple(square_matrix(n,lambda i,j:n*n*mat[i][j]) for mat in old.levels)
            locked,full = balanced_warm_start(scaled,groups)
            assert locked==warm and full==1
            stats["exact_locked_round_trips"] += 1
    assert carried_lower_bound(F(3),F(1,2),F(2))==F(5,2)
    assert can_stop(F(3),F(5,2),F(1,2))
    assert not can_stop(F(3),F(5,2),F(1,3))


if __name__=="__main__":
    stats = Counter()
    test_lifts(stats)
    test_warm_starts(stats)
    test_fractional_certificates(stats)
    print(json.dumps(dict(stats),indent=2,sort_keys=True))
