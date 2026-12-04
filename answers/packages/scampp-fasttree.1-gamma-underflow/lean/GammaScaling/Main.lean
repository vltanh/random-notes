import Mathlib

open scoped BigOperators

namespace GammaScaling

abbrev StateVector (a : ℕ) := Fin a → ℝ
abbrev Transition (a : ℕ) := Fin a → Fin a → ℝ

/-- The propositions encode the strict threshold tests for the two maximum rules. -/
def stockPull {k : ℕ} (bexp : ℝ → ℤ) (m : Fin k → ℝ) (threshold : ℤ) : Prop :=
  ∀ r, bexp (m r) < threshold

def survivingPull {k : ℕ} (bexp : ℝ → ℤ) (m : Fin k → ℝ) (threshold : ℤ) : Prop :=
  (∃ r, 0 < m r) ∧ ∀ r, 0 < m r → bexp (m r) < threshold

def evolve {a : ℕ} (p : Transition a) (v : StateVector a) (x : Fin a) : ℝ :=
  ∑ y, p x y * v y

def decode (value : ℝ) (exponent : ℤ) : ℝ := value * (2 : ℝ) ^ exponent

def centeredMix {k : ℕ} (w ell : Fin k → ℝ) (live : Finset (Fin k)) (h : ℝ) : ℝ :=
  Real.log (∑ r ∈ live, w r * Real.exp (ell r - h)) + h

def exactMix {k : ℕ} (w ell : Fin k → ℝ) (live : Finset (Fin k)) : ℝ :=
  Real.log (∑ r ∈ live, w r * Real.exp (ell r))

end GammaScaling
