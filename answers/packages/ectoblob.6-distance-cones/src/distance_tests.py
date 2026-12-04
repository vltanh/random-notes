"""Star and positive-gap cut tests for distance contrast observations."""

from fractions import Fraction as Q
from math import comb, exp, expm1, log
from statistics import median


def contrast(sums, split=0):
    if len(sums) != 3 or split not in range(3):
        raise ValueError("expected three sums and a specified quartet split")
    return tuple(value-sums[split] for i,value in enumerate(sums) if i != split)


def cone_distance(coordinates, gap=None):
    """Distance in the max norm from the star, or to the requested cut ray."""
    x, y = coordinates
    if gap is None:
        return max(abs(x),abs(y))
    if gap < 0:
        raise ValueError("expected a nonnegative cut-gap threshold")
    return max(0,abs(x-y)/2,gap-min(x,y))


def bounded_score(pair_blocks, bound, *, split=0, gap=None):
    """Pair ordering is ab, cd, ac, bd, ad, bc. Blocks have a common mean."""
    blocks = tuple(tuple(row) for row in pair_blocks)
    if not blocks or bound <= 0 or any(len(row) != 6 for row in blocks):
        raise ValueError("expected independent six-distance blocks and a positive bound")
    if any(not 0 <= value <= bound for row in blocks for value in row):
        raise ValueError("distances must lie in [0,bound]")
    means = tuple(sum(col)/len(blocks) for col in zip(*blocks))
    sums = tuple(means[i]+means[i+1] for i in (0,2,4))
    discrepancy = cone_distance(contrast(sums,split),gap)
    return min(1.0,4*exp(-len(blocks)*discrepancy**2/(8*bound**2)))


def median_score(distance_sums, groups, variances, *, split=0, gap=None):
    """Finite-variance alternative using two contrast medians of block means."""
    rows = tuple(contrast(row,split) for row in distance_sums)
    if groups < 1 or groups % 2 == 0 or not rows or len(rows) % groups:
        raise ValueError("use an odd positive number of equal nonempty groups")
    if len(variances) != 2 or min(variances) < 0:
        raise ValueError("supply upper bounds on both contrast variances")
    length = len(rows)//groups
    means = [tuple(sum(col)/length for col in zip(*rows[i:i+length]))
             for i in range(0,len(rows),length)]
    discrepancy = cone_distance(tuple(median(col) for col in zip(*means)),gap)
    if discrepancy <= 0:
        return 1.0
    total = 0.0
    for variance in variances:
        q = min(1.0,variance/(length*discrepancy**2))
        total += sum(comb(groups,i)*q**i*(1-q)**(groups-i)
                     for i in range(groups//2+1,groups+1))
    return min(1.0,total)


def effective_size(weights):
    """The reciprocal squared sum for deterministic normalized block weights."""
    weights = tuple(map(Q,weights))
    if not weights or min(weights) < 0 or sum(weights) <= 0:
        raise ValueError("expected nonnegative weights with positive total")
    return sum(weights)**2/sum(w*w for w in weights)


def _determinant_and_inverse(matrix):
    """Exact rational Gauss-Jordan with row pivoting."""
    n = len(matrix)
    work = [list(map(Q,row))+[Q(i == j) for j in range(n)] for i,row in enumerate(matrix)]
    determinant = Q(1)
    for i in range(n):
        j = next((j for j in range(i,n) if work[j][i]),None)
        if j is None:
            return Q(0),None
        if j != i:
            work[j],work[i] = work[i],work[j]
            determinant = -determinant
        pivot = work[i][i]
        determinant *= pivot
        work[i] = [x/pivot for x in work[i]]
        for j,row in enumerate(work):
            if j != i and row[i]:
                coefficient = row[i]
                work[j] = [a-coefficient*b for a,b in zip(row,work[i])]
    return determinant,tuple(tuple(row[n:]) for row in work)


def logdet_contrasts(pair_tables, split=0):
    """Return empirical contrasts and a certified rational sigma lower bound."""
    tables = tuple(tuple(tuple(map(Q,row)) for row in matrix) for matrix in pair_tables)
    if len(tables) != 6 or len(tables[0]) < 2:
        raise ValueError("expected six pair pattern tables")
    k = len(tables[0])
    if any(len(matrix) != k or any(len(row) != k for row in matrix) for matrix in tables):
        raise ValueError("all six tables must have the same square dimensions")
    distances = []
    sigma = Q(1)
    for matrix in tables:
        if any(value < 0 for row in matrix for value in row) or sum(map(sum,matrix)) != 1:
            raise ValueError("pair pattern frequencies must be nonnegative and sum to one")
        determinant,inverse = _determinant_and_inverse(matrix)
        if determinant <= 0:
            return None
        # ||A||2 <= sqrt(||A||1 ||A||inf) <= max(||A||1,||A||inf).
        norm = max(*(sum(map(abs,row)) for row in inverse),
                   *(sum(map(abs,col)) for col in zip(*inverse)))
        sigma = min(sigma,1/norm)
        distances.append((log(determinant.denominator)-log(determinant.numerator))/k)
    sums = tuple(distances[i]+distances[i+1] for i in (0,2,4))
    return contrast(sums,split),sigma


def logdet_score(pair_tables, n_eff, *, split=0, gap=None):
    """Finite-valid test of the specified population log-det quartet contrast."""
    if n_eff <= 0:
        raise ValueError("positive effective sample size required")
    tables = tuple(pair_tables)
    result = logdet_contrasts(tables,split)
    if result is None:
        return 1.0
    coordinates,sigma = result
    k = len(tables[0])
    discrepancy = cone_distance(coordinates,gap)
    radius = sigma/k * -expm1(-discrepancy/4)
    return min(1.0,12*k*k*exp(-2*n_eff*radius**2))
