import DisplayedAssignment.Defs

open DisplayedAssignment
open scoped BigOperators

namespace DisplayedAssignmentChallenge

theorem optimum_exists {B : Type} [Fintype B] (fixed : ℝ) (loss : B → Bool → ℝ) :
    (∃ z, score fixed loss z = optimalScore fixed loss) ∧
      ∀ z, optimalScore fixed loss ≤ score fixed loss z := by
  sorry

theorem all_optima_are_products {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (z : B → Bool) :
    score fixed loss z = optimalScore fixed loss ↔
      ∀ b, loss b (z b) = min (loss b false) (loss b true) := by
  sorry

theorem forcing_one_choice {B : Type} [Fintype B] (fixed : ℝ)
    (loss : B → Bool → ℝ) (b : B) (x : Bool) :
    (∃ z, z b = x ∧ score fixed loss z = optimalScore fixed loss + forcingCost loss b x) ∧
      ∀ z, z b = x → optimalScore fixed loss + forcingCost loss b x ≤ score fixed loss z := by
  sorry

-- Once either component tail has size at most α, the intersection rule
-- is bounded by that event regardless of dependence between the two tests.
theorem intersection_union_size {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (A C : Set Ω) (α : ENNReal)
    (h : μ A ≤ α ∨ μ C ≤ α) : μ (A ∩ C) ≤ α := by
  sorry

end DisplayedAssignmentChallenge
