import Mathlib

namespace DisplayedAssignment

open scoped BigOperators

noncomputable def score {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (z : B → Bool) : ℝ :=
  fixed + ∑ b, loss b (z b)

noncomputable def optimalScore {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) : ℝ :=
  fixed + ∑ b, min (loss b false) (loss b true)

noncomputable def forcingCost {B : Type} (loss : B → Bool → ℝ)
    (b : B) (x : Bool) : ℝ :=
  loss b x - min (loss b false) (loss b true)

end DisplayedAssignment
