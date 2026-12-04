import MulticopyScoring.Model

namespace MulticopyScoringDraft

open Finset
open scoped BigOperators

theorem interior_adjacent_occurrences {Copy : Type*} [DecidableEq Copy]
    (leading middle trailing : List Copy) (unique : (leading ++ middle ++ trailing).Nodup) :
    ((adjacent (leading ++ middle ++ trailing)).filter
      (fun pair => decide (pair.1 ∈ middle ∧ pair.2 ∈ middle))).length =
      middle.length - 1 := by
  sorry

theorem descendant_signed_coefficient (visits : ℕ) :
    speciesCoefficient visits (visits - 1) = if 0 < visits then 1 else 0 := by
  sorry

theorem descendant_colored_sum {Species : Type*} [DecidableEq Species]
    (all : Finset Species) (color : Species → Fin 3) (i : Fin 3) (visits : Species → ℕ) :
    (∑ s ∈ all.filter (fun s => color s = i), speciesCoefficient (visits s) (visits s - 1)) =
      (ColorCount (all.filter fun s => 0 < visits s) color i : ℤ) := by
  sorry

theorem exterior_pairwise_disjoint {Species : Type*} [DecidableEq Species]
    (siblings toward : ℕ → Finset Species)
    (speciationCuts : ∀ i, Disjoint (siblings i) (toward i))
    (lowerInside : ∀ i j, i < j → siblings j ⊆ toward i) :
    ∀ i j, i < j → Disjoint (siblings i) (siblings j) := by
  sorry

theorem exterior_color_pass {Species : Type*} [DecidableEq Species]
    (outside sibling : Finset Species) (color : Species → Fin 3) (i : Fin 3)
    (flag : Bool) (safe : flag = true → Disjoint outside sibling) :
    ColorCount (ExteriorUpdate flag outside sibling) color i =
      ColorCount outside color i + if flag then ColorCount sibling color i else 0 := by
  sorry

theorem tag_cardinality_test {Species : Type*} [DecidableEq Species]
    (a b : Finset Species) : (a ∪ b).card = a.card + b.card ↔ Disjoint a b := by
  sorry

theorem unbalanced_weight_equivalence (a b c : ℕ) :
    ((a.choose 2 * b + b.choose 2 * a) * c : ℕ) * 2 =
      a * b * c * (a + b - 2) := by
  sorry

theorem transfer_optimality {Tree : Type*}
    (allowed : Set Tree) (exactScore batchScore : Tree → ℕ) (best : Tree)
    (same : ∀ tree ∈ allowed, exactScore tree = batchScore tree)
    (batchOptimal : IsOptimal allowed batchScore best) :
    IsOptimal allowed exactScore best := by
  sorry

theorem seed_success_bound (p failure : ℝ) (k : ℕ)
    (missProbability : failure ≤ (1 - p)^k) :
    1 - (1 - p)^k ≤ 1 - failure := by
  sorry

end MulticopyScoringDraft
