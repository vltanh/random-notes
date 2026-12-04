"""Exact interval certificate for the positive-loss quartet separation."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product


GRID = 2**192


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    @staticmethod
    def rounded(lo, hi):
        a, b = Q(lo) * GRID, Q(hi) * GRID
        return Box(Q(a.numerator // a.denominator, GRID),
                   Q(-((-b.numerator) // b.denominator), GRID))

    @staticmethod
    def exact(x):
        return Box(Q(x), Q(x))

    def __add__(self, other):
        return Box.rounded(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Box.rounded(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        corners = [a*b for a,b in product((self.lo, self.hi), (other.lo, other.hi))]
        return Box.rounded(min(corners), max(corners))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * Box.rounded(1/other.hi, 1/other.lo)


ONE = Box.exact(1)
PL = Q(8,675)
RAW = Q(2,45)
AB = ((0, 1), (2, 3))
AC = ((0, 2), (1, 3))
AD = ((0, 3), (1, 2))


def exp_minus(x):
    """For nonnegative x, enclose exp(-x) by inverting positive Taylor sums."""
    x = Q(x)
    assert x >= 0
    levels = 0
    while x > 1:
        x /= 2
        levels += 1
    term = total = Q(1)
    for n in range(1, 65):
        term *= x/n
        total += term
    tail = term * x / 65 / (1-x/66)
    box = Box.rounded(1/(total+tail), 1/total)
    for _ in range(levels):
        box = box * box
    return box


def integrate_separation(lambda_plus_mu, c, T):
    """Integral of exp[-(lambda+mu)(T-s)-cs] on [0,T]."""
    a, b = sorted((lambda_plus_mu, c))
    if a == b:
        return Box.exact(T) * exp_minus(a*T)
    return (exp_minus(a*T)-exp_minus(b*T)) / Box.exact(b-a)


def pairing(v, split):
    (a,b),(c,d) = split
    return v[a]*v[b]+v[c]*v[d]


def error_bound(lam, terminals, interiors, inner_rates):
    H = sum(c*t for c,t in zip(inner_rates, interiors))
    q = lam*max(terminals)
    assert 11*q/4 < 1
    tail = 120*q**3/(1-11*q/4)
    inner_merger = Box.exact(120*H)*(ONE-exp_minus(lam*sum(terminals)))
    ul, ur = (exp_minus(lam*t) for t in interiors)
    ml = (Box.exact(2)-ul)/(ul*ul)
    mr = (Box.exact(2)-ur)/(ur*ur)
    inner_birth = (ml*mr-ul*ur)/exp_minus(lam*sum(terminals))
    return tail + inner_merger.hi + inner_birth.hi


def finite_gap(lam, mu, terminals, rates, interiors, inner_rates, gamma, competitor):
    H = sum(c*t for c,t in zip(inner_rates, interiors))
    present = exp_minus((lam+mu)*(sum(terminals)+sum(interiors)))
    survival = [Box.exact(lam)*integrate_separation(lam+mu,c,T)
                for c,T in zip(rates,terminals)]
    baseline = ONE-exp_minus(H)
    coherent = present * (baseline + Box.exact(gamma) *
                          (pairing(survival, AB)-pairing(survival, competitor)))
    err = error_bound(lam, terminals, interiors, inner_rates)
    return Box.rounded(coherent.lo-err, coherent.hi+err)


def check_pair_order():
    evaluations = 0
    for x,y,z,w in combinations(range(9),4):
        assert x*y+z*w-x*z-y*w == (z-y)*(w-x) > 0
        assert x*y+z*w-x*w-y*z == (w-y)*(z-x) > 0
        evaluations += 1
    print(f"Checked rearrangement identities on {evaluations} ordered quadruples.")


def check_separation():
    assert PL / RAW == Q(4,15)
    delta = exp_minus(Q(4))
    h = Q(1,2500)
    assert PL*delta.hi < h < RAW*delta.lo
    lam, mu = Q(1,10**10), Q(1)
    T = (Q(1),)*4
    c = (Q(1),Q(2),Q(1),Q(2))
    inner = (lam**2/5000,)*2
    cr = (Q(1),)*2
    scale = exp_minus(Q(4))*Box.exact(lam**2)
    for score, gamma in [("anchor classes", PL), ("exclusion only", RAW)]:
        to_AC = finite_gap(lam,mu,T,c,inner,cr,gamma,AC)/scale
        to_AD = finite_gap(lam,mu,T,c,inner,cr,gamma,AD)/scale
        assert to_AD.lo > 0
        if score == "anchor classes":
            assert to_AC.lo > 0
        else:
            assert to_AC.hi < 0
        print(f"{score}, normalized true-vs-AC bounds: "
              f"[{float(to_AC.lo):.10f}, {float(to_AC.hi):.10f}]")


if __name__ == "__main__":
    check_pair_order()
    check_separation()
