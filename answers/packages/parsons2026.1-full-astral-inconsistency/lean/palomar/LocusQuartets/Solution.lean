module

public import LocusQuartets.Defs

set_option autoImplicit false

@[expose] public section

namespace LocusQuartetsChallenge

open LocusQuartets

theorem disjoint_exterior_anchor_score (g : GeneTree) (h : (tips g).Nodup)
    (species : ℕ → Fin 4) (s : Split) :
    ((anchorVotes species ∅ g).filter (fun x => x = s)).length =
      groupedScore species g s := by
  sorry

theorem six_lineage_class_totals :
    twoTwoHistories.length = 2700 ∧
    twoTwoTotal Split.ab_cd = 452 ∧
    twoTwoTotal Split.ac_bd = 420 ∧
    twoTwoTotal Split.ad_bc = 420 := by
  sorry

theorem group_advantage :
    ((twoTwoTotal Split.ab_cd : ℚ) - twoTwoTotal Split.ac_bd) /
      twoTwoHistories.length = 8/675 := by
  sorry

theorem reference_class_lower (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7) :
    λ^2 / 10800 < classContrast λ := by
  sorry

theorem positive_loss_class_gap (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7)
    (m : CoupledMeans λ (λ^3) (λ^4)) :
    λ^2 / 30000 < m.withLossResolved := by
  sorry

theorem eventual_discordant_preference (scoreGap : ℕ → ℝ) (g : ℝ) (positive : 0 < g)
    (converges : Filter.Tendsto scoreGap Filter.atTop (nhds g)) :
    ∀ᶠ n in Filter.atTop, 0 < scoreGap n := by
  sorry

end LocusQuartetsChallenge
