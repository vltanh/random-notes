import AdaptiveQuintets.Model

namespace AdaptiveQuintetsDraft

open Finset
open scoped BigOperators

theorem rooted_triplet_selects_branch {Root : Type*}
    (query : CentroidQuery Root) (position : Root)
    (restrictionLaw : ∀ r, query.outgroup r = query.branch r)
    (reply : Fin 3) (hReply : reply = query.outgroup position) :
    reply = query.branch position := by
  sorry

theorem centroid_count_contraction (m : ℕ) (branches : Fin 3 → ℕ)
    (balanced : ∀ branch, 2 * branches branch ≤ m + 1)
    (reply : Fin 3) (nonempty : 0 < branches reply) :
    2 * (branches reply - 1) ≤ m - 1 := by
  sorry

theorem logarithmic_root_search (remaining : ℕ → ℕ) (q : ℕ)
    (halving : Contracts remaining q) (nonempty : 0 < remaining q)
    (hBudget : remaining 0 ≤ 2 ^ q) :
    remaining q = 1 := by
  sorry

theorem adaptive_lower_bound (n q : ℕ)
    (encode : Fin (2 * n - 3) → (Fin q → Fin 7))
    (distinguishes : Function.Injective encode) :
    2 * n - 3 ≤ 7 ^ q := by
  sorry

theorem fixed_panel_covers_vertices {Root : Type*}
    (n q : ℕ) (branching : Fin q → Finset (Fin (n - 2)))
    (reply : Root → Fin q → Fin 7) (distinguishes : Function.Injective reply)
    (incident : Fin (n - 2) → Fin 3 → Root)
    (distinct : ∀ v, Function.Injective (incident v))
    (unseen : ∀ v i, v ∉ branching i → ∀ a b,
      reply (incident v a) i = reply (incident v b) i) :
    ∀ v, ∃ i, v ∈ branching i := by
  sorry

theorem fixed_panel_cardinality (n q : ℕ)
    (branching : Fin q → Finset (Fin (n - 2)))
    (perQuintet : ∀ i, (branching i).card ≤ 3)
    (coverage : ∀ v, ∃ i, v ∈ branching i) :
    n - 2 ≤ 3 * q := by
  sorry

theorem lineage_probability_sum (r : ℕ) (hMin : 1 ≤ r) (hMax : r ≤ 5)
    (x : ℝ) (hPos : 0 < x) (hSmall : x < 1) :
    (∑ j ∈ Finset.Icc 1 r, survivors r j x) = 1 := by
  sorry

theorem quintet_grid_separates (truth estimate good wrong : Fin 15 → ℝ)
    (gap : ℝ) (hGap : 0 < gap)
    (observed : Within estimate truth (gap / 4))
    (approximation : Within good truth (gap / 4))
    (otherRoot : ∃ i, gap ≤ |wrong i - truth i|) :
    Within good estimate (gap / 2) ∧ ¬ Within wrong estimate (gap / 2) := by
  sorry

theorem adaptive_true_trace (first q : ℕ) (next : ℕ → ℕ → ℕ)
    (truth empirical : ℕ → ℕ)
    (correct : ∀ i < q, empirical (Follow first next truth i) =
      truth (Follow first next truth i)) :
    ∀ i ≤ q, Follow first next empirical i = Follow first next truth i := by
  sorry

theorem finite_sample_sum (quartets quintets : ℕ) (p4 p5 pError : ℝ)
    (local4 : Fin quartets → ℝ) (local5 : Fin quintets → ℝ)
    (pBound4 : ∀ i, local4 i ≤ p4) (pBound5 : ∀ i, local5 i ≤ p5)
    (unionBound : pError ≤ (∑ i, local4 i) + ∑ i, local5 i) :
    pError ≤ (quartets : ℝ) * p4 + (quintets : ℝ) * p5 := by
  sorry

end AdaptiveQuintetsDraft
