import TripletLikelihood.Model

namespace TripletLikelihoodDraft

open Finset
open scoped BigOperators

theorem rectangle_difference {Taxon : Type*} [DecidableEq Taxon]
    (upper lower sector : Finset Taxon) (nested : lower ⊆ upper) :
    ((upper \ lower) ∩ sector).card =
      (upper ∩ sector).card - (lower ∩ sector).card := by
  sorry

theorem telescope_sibling_intervals {Taxon : Type*} [DecidableEq Taxon]
    (outer middle inner : Finset Taxon)
    (innerNested : inner ⊆ middle) (middleNested : middle ⊆ outer) :
    (outer \ middle) ∪ (middle \ inner) = outer \ inner := by
  sorry

theorem gathered_log_terms {Observation : Type*} [DecidableEq Observation]
    (observations : Finset Observation) (agrees : Observation → Bool) (t : ℝ) :
    (∑ q ∈ observations,
      if agrees q then Real.log (1 - (2 / 3 : ℝ) * Real.exp (-t))
      else -(Real.log 3 + t)) =
      binScore (observations.filter (fun q => agrees q = true)).card
        (observations.filter (fun q => agrees q = false)).card t := by
  sorry

theorem kernel_derivative (concordant discordant : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (binScore concordant discordant)
      ((2 * (concordant : ℝ) * Real.exp (-t)) / (3 - 2 * Real.exp (-t)) - (discordant : ℝ)) t := by
  sorry

theorem kernel_concave (concordant discordant : ℕ) :
    ConcaveOn ℝ (Set.Ici 0) (binScore concordant discordant) := by
  sorry

theorem edge_directional_sum {Node Edge : Type*}
    [DecidableEq Node] [DecidableEq Edge]
    (lower upper : Node) (below : Edge → Node → Bool) (e : Edge)
    (crossed : (below e lower = true ∧ below e upper = false)) (weight : ℝ) :
    (if below e lower then weight else 0) -
      (if below e upper then weight else 0) = weight := by
  sorry

theorem discordance_box {Edge : Type*} [DecidableEq Edge]
    (rows : List (Row Edge)) (lengths : Edge → ℝ) (nonnegative : ∀ e, 0 ≤ lengths e)
    (e : Edge) :
    score rows lengths ≤ -(discordantThrough rows e : ℝ) * lengths e := by
  sorry

theorem concordant_ray_increase {Edge : Type*} [DecidableEq Edge]
    (rows : List (Row Edge)) (lengths : Edge → ℝ) (nonnegative : ∀ e, 0 ≤ lengths e)
    (e : Edge) (noDiscordance : discordantThrough rows e = 0)
    (observed : ∃ row ∈ rows, e ∈ row.path ∧ 0 < row.concordant)
    (step : ℝ) (positive : 0 < step) :
    score rows lengths <
      score rows (Function.update lengths e (lengths e + step)) := by
  sorry

theorem box_gap_certificate {Edge : Type*} [Fintype Edge]
    (x y upper g : Edge → ℝ) (inside : ∀ e, 0 ≤ y e ∧ y e ≤ upper e) :
    (∑ e, g e * (y e - x e)) ≤
      ∑ e, max (g e) 0 * (upper e - x e) - min (g e) 0 * x e := by
  sorry

end TripletLikelihoodDraft
