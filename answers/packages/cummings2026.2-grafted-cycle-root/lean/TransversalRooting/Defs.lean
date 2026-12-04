import Mathlib

namespace TransversalRooting

def clockwise {m : ℕ} (a b : Fin m) : ℕ :=
  (b.val + m - a.val) % m

def separatesOnClockwiseArc {m : ℕ} (a b x : Fin m) : Prop :=
  0 < clockwise a x ∧ clockwise a x ≤ clockwise a b

def sameProjectedArc {m : ℕ} (panel : Finset (Fin m)) (a b : Fin m) : Prop :=
  ¬ (∃ u ∈ panel, separatesOnClockwiseArc a b u) ∨
    ¬ (∃ v ∈ panel, ¬ separatesOnClockwiseArc a b v)

def balancedCut (length j : ℕ) : ℕ := j * length / min 5 length

def attenuation (length : ℝ) : ℝ := Real.exp (-6 * length)

end TransversalRooting
