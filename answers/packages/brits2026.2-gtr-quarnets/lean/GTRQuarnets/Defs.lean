import Mathlib

open scoped BigOperators

namespace GTRQuarnets

abbrev Spectrum (d : ℕ) := Fin (d + 1) → ℝ

def productMoment {X : Type} [Fintype X] {d : ℕ}
    (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (i j k : Fin (d + 1)) : ℝ :=
  ∑ x, pi x * phi i x * phi j x * phi k x

/-- Orthonormality and completeness in the finite weighted function space. -/
def stationaryBasis {X : Type} [Fintype X] {d : ℕ}
    (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ) : Prop :=
  (∀ x, 0 < pi x) ∧ (∑ x, pi x) = 1 ∧ (∀ x, phi 0 x = 1) ∧
  (∀ i j, (∑ x, pi x * phi i x * phi j x) = if i = j then 1 else 0) ∧
  (∀ (g : X → ℝ) x,
    g x = ∑ i, (∑ y, pi y * g y * phi i y) * phi i x)

def leftPair {d : ℕ} (f A B : Spectrum d) : Spectrum d :=
  fun h => A h + B h * f h

def rightPair {d : ℕ} (f A B : Spectrum d) : Spectrum d :=
  fun h => A h * f h + B h

def parentLeft {d : ℕ} (f A B : Spectrum d) : Spectrum d :=
  fun h => Real.sqrt (f h * leftPair f A B h / rightPair f A B h)

def parentRight {d : ℕ} (f A B : Spectrum d) : Spectrum d :=
  fun h => Real.sqrt (f h * rightPair f A B h / leftPair f A B h)

def hybridArm {d : ℕ} (f A B : Spectrum d) : Spectrum d :=
  fun h => Real.sqrt (leftPair f A B h * rightPair f A B h / f h)

def trinetCoefficient {X : Type} [Fintype X] {d : ℕ}
    (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (f A B : Spectrum d) (i j k : Fin (d + 1)) : ℝ :=
  productMoment pi phi i j k * (A k * f j + B k * f i)

def middleScores (b c A B : ℝ) : ℝ × ℝ × ℝ :=
  (A/b+B*c, A*b+B*c, A*b+B/c)

def bridgeFactor (r s k lambda ell : ℝ) : ℝ :=
  r * s * k * Real.exp (-lambda * ell)

end GTRQuarnets
