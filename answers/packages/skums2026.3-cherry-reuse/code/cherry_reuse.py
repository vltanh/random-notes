"""Affine lifts, coefficient transport and feasible balanced starts for BME."""

from dataclasses import dataclass
from fractions import Fraction as F


def square_matrix(n, entries):
    return tuple(tuple(entries(i,j) for j in range(n)) for i in range(n))


@dataclass(frozen=True)
class NativePoint:
    probabilities: tuple
    levels: tuple

    @property
    def order(self):
        return len(self.probabilities)

    @property
    def cap(self):
        return len(self.levels)-1

    def moments(self, level):
        return tuple(tuple(sum(F(mass,2**(power*d)) for d,mass in enumerate(row,1)
                               if d >= level)
                           for row in self.probabilities)
                     for power in (0,1,2))


def parent_map(groups):
    """Return the parent and aggregation weight of each old taxon."""
    if any(len(group) not in (1,2) for group in groups):
        raise ValueError("groups must be singletons or disjoint cherry pairs")
    pairs = [(i,p,F(1,len(group))) for p,group in enumerate(groups) for i in group]
    if sorted(i for i,_,_ in pairs) != list(range(len(pairs))):
        raise ValueError("groups must partition the old taxon indices")
    pairs.sort()
    return tuple(p for _,p,_ in pairs), tuple(a for _,_,a in pairs)


def expand(point, groups, output_cap):
    """Lift a reduced native point with the stated parent-cap envelopes."""
    if len(groups) != point.order or output_cap < point.cap:
        raise ValueError("incompatible groups or output cap")
    parents, weights = parent_map(groups)
    n = len(parents)
    probabilities = []
    for p,a in zip(parents,weights):
        row = point.probabilities[p]
        if len(row) != point.cap:
            raise ValueError("invalid depth row")
        if a==F(1,2):
            row = (F(0),)+row
        if any(row[output_cap:]):
            raise ValueError("expanded taxon exceeds the original cap")
        probabilities.append((row+(F(0),)*output_cap)[:output_cap])

    second = []
    for row in point.probabilities:
        tails = [F(0)] * (output_cap+2)
        for depth in range(len(row),0,-1):
            tails[depth] = tails[depth+1] + F(row[depth-1],4**depth)
        tails[0] = tails[1]
        second.append(tails)

    levels = []
    zero_matrix = square_matrix(point.order,lambda i,j:F(0))
    for k in range(output_cap+1):
        base = point.levels[k] if k <= point.cap else zero_matrix
        def entry(i,j):
            p,q = parents[i],parents[j]
            value = weights[i]*weights[j]*base[p][q]
            if i == j and weights[i]==F(1,2):
                value += (second[p][max(k-1,0)]-second[p][k])/4
            return value
        levels.append(square_matrix(n,entry))
    return NativePoint(tuple(probabilities),tuple(levels))


def reduce_dissimilarity(dissimilarity, groups):
    """Return the contracted mean dissimilarities and the additive score."""
    parent_map(groups)
    reduced = square_matrix(len(groups),
        lambda p,q: sum(F(dissimilarity[i][j],len(groups[p])*len(groups[q]))
                        for i in groups[p] for j in groups[q]) if p!=q else F(0))
    offset = sum(F(dissimilarity[group[0]][group[1]],2) for group in groups if len(group)==2)
    return reduced, offset


def pullback_cut(coefficient, groups):
    """Return reduced matrix coefficients and shifted-diagonal coefficients."""
    _,weights = parent_map(groups)
    reduced = square_matrix(
        len(groups),lambda p,q: sum(weights[i]*weights[j]*coefficient[i][j]
                                     for i in groups[p] for j in groups[q]))
    diagonal = tuple(sum(F(coefficient[i][i],4) for i in group) if len(group)==2 else F(0)
                     for group in groups)
    return reduced, diagonal


def bme_value(point, dissimilarity, unrooted):
    """Evaluate the journal ordered-pair objective exactly."""
    betas = [1]+[3*4**(k-1) for k in range(1,point.cap+1)]
    if unrooted:
        betas[:2] = [2,2]
    return sum(beta*sum(value*dissimilarity[i][j] for i,row in enumerate(mat)
                        for j,value in enumerate(row))
               for beta,mat in zip(betas,point.levels))


def balanced_warm_start(normalized, groups):
    """Feasible compressed normalized matrices and the mixing coefficient."""
    parent_map(groups)
    n = len(normalized[0])
    m = len(groups)
    if (n < 4 or n & (n-1) or n != 2*m or len(normalized) != n.bit_length()
            or any(len(group)!=2 for group in groups)):
        raise ValueError("expected a balanced lift and a full batch of disjoint pairs")

    averages = []
    for level in normalized[1:-2]:
        averages.append(square_matrix(
            m,lambda p,q: sum(F(level[i][j],4) for i in groups[p] for j in groups[q])))
    deficits = [tuple(1-level[i][i] for i in range(m)) for level in averages]
    eta = max((max(delta) for delta in deficits),default=F(0))
    lam = 1/(1+8*eta)
    result = [square_matrix(m,lambda i,j:F(1))]
    for k,(mat,delta) in enumerate(zip(averages,deficits),1):
        total = sum(delta)
        d = m >> k
        off = F(d-1,m-1)
        def entry(i,j):
            if i==j:
                return F(1)
            correction = -(delta[i]+delta[j])/(m-2) + total/F((m-1)*(m-2))
            return lam*(mat[i][j]+correction)+(1-lam)*off
        result.append(square_matrix(m,entry))
    result.append(square_matrix(m,lambda i,j:F(i==j)))
    return tuple(result),lam


def carried_lower_bound(old_lower, offset, additional_bound=None):
    inherited = old_lower-offset
    return inherited if additional_bound is None else max(inherited,additional_bound)


def can_stop(upper, lower, tolerance):
    if tolerance < 0 or upper < lower:
        raise ValueError("require valid ordered score bounds and a nonnegative tolerance")
    return upper-lower <= tolerance
