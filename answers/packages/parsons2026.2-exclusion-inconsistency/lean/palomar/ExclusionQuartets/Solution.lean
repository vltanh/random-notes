module

public import ExclusionQuartets.Defs

set_option autoImplicit false

@[expose] public section

namespace ExclusionQuartetsChallenge

open ExclusionQuartets

theorem six_lineage_counts :
    twoTwoHistories.length = 2700 ∧
    twoTwoScore (some Split.ab_cd) = 236 ∧
    twoTwoScore (some Split.ac_bd) = 206 ∧
    twoTwoScore (some Split.ad_bc) = 206 ∧
    twoTwoScore none = 2052 := by
  sorry

theorem fixed_tuple_grouping_excess :
    (twoTwoScore (some Split.ab_cd) : ℚ) / twoTwoHistories.length -
      (twoTwoScore (some Split.ac_bd) : ℚ) / twoTwoHistories.length = 1/90 := by
  sorry

theorem reference_lower_bound (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7) :
    λ^2 / 2880 < starContrast λ := by
  sorry

theorem positive_loss_expected_gap (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7)
    (m : CoupledMeans λ (λ^3) (λ^4)) :
    λ^2 / 10^4 < m.withLossResolved := by
  sorry

theorem eventual_discordant_preference (scoreGap : ℕ → ℝ) (g : ℝ) (positive : 0 < g)
    (converges : Filter.Tendsto scoreGap Filter.atTop (nhds g)) :
    ∀ᶠ n in Filter.atTop, 0 < scoreGap n := by
  sorry

end ExclusionQuartetsChallenge
