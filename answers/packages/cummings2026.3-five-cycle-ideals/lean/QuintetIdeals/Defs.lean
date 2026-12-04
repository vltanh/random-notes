import Mathlib

namespace QuintetIdeals

abbrev Observed := MvPolynomial (Fin 6) ℂ
abbrev Parameters := MvPolynomial (Fin 5) ℂ

-- The six observations remaining after the affine and graph eliminations.
def a : Observed := MvPolynomial.X 0
def b : Observed := MvPolynomial.X 1
def c : Observed := MvPolynomial.X 2
def d : Observed := MvPolynomial.X 3
def f : Observed := MvPolynomial.X 4
def k : Observed := MvPolynomial.X 5

def s : Observed := b - 1
def numeratorSmall : Observed := d - a
def numeratorCubic : Observed := b * a - d
def numeratorT : Observed := numeratorCubic + s * c
def numeratorR : Observed := numeratorCubic + s * f

def numerator0 : Observed := b * numeratorR ^ 3 - numeratorCubic * numeratorT ^ 2

def numerator4 : Observed :=
  (3 * k * s + 2 * numeratorCubic) * numeratorT ^ 6 -
    3 * b * numeratorR ^ 3 * numeratorT ^ 4 -
    numeratorSmall * b ^ 3 * numeratorR ^ 6

def numerator5 : Observed :=
  let P := d - b * a
  (a * s + P) * (k * s - P) ^ 3 - P * (f * s - P) ^ 3

-- Free effective parameter coordinates in the reduced maps.
def pb : Parameters := MvPolynomial.X 0
def py : Parameters := MvPolynomial.X 1
def pt : Parameters := MvPolynomial.X 2
def px : Parameters := MvPolynomial.X 3
def pz : Parameters := MvPolynomial.X 4

def reducedMap (coordinates : Fin 6 → Parameters) : Observed →+* Parameters :=
  MvPolynomial.eval₂Hom MvPolynomial.C coordinates

def model0 : Observed →+* Parameters :=
  let n := pb * pt * px ^ 3
  let last := pz * px ^ 3 * pb * (pt + px ^ 3 * pb ^ 2 * py)
  reducedMap ![n + py, pb, pt - n, n + pb * py, pt * px - n, last]

def model4 : Observed →+* Parameters :=
  let n := MvPolynomial.C ((1 : ℂ) / 5) * (3 * pt * pz * px ^ 3 * pb - 2 * py * px ^ 6 * pb ^ 3)
  let last := pb * pt * px ^ 3 - MvPolynomial.C ((2 : ℂ) / 3) * n +
    MvPolynomial.C ((1 : ℂ) / 3) * py * pb ^ 3 * px ^ 6
  reducedMap ![n + py, pb, pt - n, n + pb * py, pt * px - n, last]

def model5 : Observed →+* Parameters :=
  let p := py * px ^ 6 * pb ^ 3
  reducedMap ![py - p, pb, pt + p, pb * py - p, pz + p, pb * px ^ 2 * pz + p]

def isFullReducedIdeal (model : Observed →+* Parameters) (numerator : Observed) : Prop :=
  ∃ F : Observed, s * F = numerator ∧ ¬ (s ∣ F) ∧ Irreducible F ∧
    model.ker = Ideal.span {F}

end QuintetIdeals
