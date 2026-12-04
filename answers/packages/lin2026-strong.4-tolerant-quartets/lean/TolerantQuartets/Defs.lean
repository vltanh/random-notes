import Mathlib

open scoped BigOperators

namespace TolerantQuartets

abbrev Four (X : Type) := Fin 4 → X

def normalization (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (n : ℝ)^4

def groupCollisionBound (n : ℝ) (k : ℝ) : ℝ := 6 * (k - 1) / (n - 1)

def averageReward {U : Type} [Fintype U] (values : U → ℝ) : ℝ :=
  (∑ u, values u) / (Fintype.card U : ℝ)

noncomputable def originalValue {X G : Type} [Fintype X] (payoff : Four X → Four G → ℝ)
    (label : X → G) : ℝ := by
  classical
  exact averageReward (fun w : Four X =>
    if Function.Injective w then payoff w (label ∘ w) else 0)

noncomputable def copyValue {X R G : Type} [Fintype X] [Fintype R]
    (payoff : Four X → Four G → ℝ) (label : X × R → G) : ℝ := by
  classical
  exact averageReward (fun w : Four (X × R) =>
    if Function.Injective (Prod.fst ∘ w) then payoff (Prod.fst ∘ w) (label ∘ w) else 0)

end TolerantQuartets
