"""Replay the optional spectral partition on exact rational F examples."""
from fractions import Fraction as Q
from math import comb
from taxon_splits import spectral_partition
from verify import forward


def spectral_fixtures():
    count = 0
    for n in range(4,12):
        for size in range(2,n-1):
            side = frozenset(range(1,size+1))
            # The single internal split can have any positive coalescent length.
            f = forward(n, [(Q(1), {side: Q(1,2)})])
            observed, gap = spectral_partition(f)
            assert observed in (side, frozenset(range(n))-side)
            assert gap > 0
            # Competition from a compatible split with much smaller weight.
            if size > 2:
                second = frozenset(range(1,size))
                first, small = Q(1,1000), Q(1,10**7)
                a,b = size,n-size
                leading = first*Q(n*(a-1)*(b-1),3)
                remainder = Q((n-1)*comb(n-2,2),3)*(first+small)**2
                other = small*Q(n*(a-2)*b,3)
                radius = remainder + other
                smallest_sq = min(Q(b,a*n),Q(a,b*n))
                assert radius < leading
                assert 2*radius**2 < smallest_sq*(leading-radius)**2
                f = forward(n, [(Q(1), {side:first, second:small})])
                observed, gap = spectral_partition(f)
                assert observed in (side, frozenset(range(n))-side)
                assert gap > 0
            count += 1
    return count


if __name__ == "__main__":
    print(f"Verified {spectral_fixtures()} spectral families with exact rational F input.")
