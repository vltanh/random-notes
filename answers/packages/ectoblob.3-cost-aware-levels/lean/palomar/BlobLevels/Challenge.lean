import BlobLevels.Defs

open BlobLevels

namespace BlobLevelsChallenge

/-- Rounding beta down to an included cutoff preserves every star decision. -/
theorem round_beta_down {E : Type*} (score : E → ℝ) (grid : Finset ℝ)
    (beta snap : ℝ) (hgrid : ∀ e, score e ∈ grid)
    (hle : snap ≤ beta) (hmax : ∀ g ∈ grid, g ≤ beta → g ≤ snap) :
    ∀ e, starSurvives (score e) beta ↔ starSurvives (score e) snap := by
  sorry

/-- Rounding alpha up preserves every strict T1 rejection, including ties. -/
theorem round_alpha_up {I : Type*} (score : I → ℝ) (grid : Finset ℝ)
    (alpha snap : ℝ) (hgrid : ∀ i, score i ∈ grid)
    (hle : alpha ≤ snap) (hmin : ∀ g ∈ grid, alpha ≤ g → snap ≤ g) :
    ∀ i, t1Rejects (score i) alpha ↔ t1Rejects (score i) snap := by
  sorry

/-- The recurrence for the two-dimensional nonincreasing-schedule transition. -/
theorem suffix_cost_recurrence (rows cols i j : ℕ)
    (cost : ℕ → ℕ → WithTop ℝ) (hi : i < rows) (hj : j < cols) :
    suffixCost rows cols i j cost =
      min (cost i j) (min (suffixCost rows cols (i+1) j cost)
        (suffixCost rows cols i (j+1) cost)) := by
  sorry

/-- The minimax lower bound from the two testing errors and their TV gap. -/
theorem weighted_obstruction (falseCost missCost gap fp fn : ℝ)
    (hfalse : 0 < falseCost) (hmiss : 0 < missCost) (htv : 1 - gap ≤ fp + fn) :
    weightedMinimaxBound falseCost missCost gap ≤ max (falseCost * fp) (missCost * fn) := by
  sorry

end BlobLevelsChallenge
