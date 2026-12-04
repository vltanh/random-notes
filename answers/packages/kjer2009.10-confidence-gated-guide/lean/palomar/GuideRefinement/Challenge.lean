import GuideRefinement.Main

open scoped BigOperators

namespace GuideRefinement

theorem passes_lower_threshold {C : Type} (confidence : C → ℚ) {s t : ℚ}
    (hs : s ≤ t) (h : passes confidence t) : passes confidence s := by
  sorry

theorem exact_margin {B G : Type} [Fintype B] (M : Model B G) (u v : G) :
    (∀ scenario, margin M u v ≤ improvement M u v scenario) ∧
      ∃ scenario, improvement M u v scenario = margin M u v := by
  sorry

theorem positive_margin_iff {B G : Type} [Fintype B] (M : Model B G) (u v : G) :
    0 < margin M u v ↔ ∀ scenario, 0 < improvement M u v scenario := by
  sorry

theorem margins_compose {B G : Type} [Fintype B] (M : Model B G) (u v w : G) :
    margin M u v + margin M v w ≤ margin M u w := by
  sorry

theorem frozen_epoch_bound {B G : Type} [Fintype B] [Fintype G]
    (M : Model B G) (moves : List G)
    (steps : moves.IsChain (fun a b => 0 < margin M a b)) :
    moves.length ≤ Fintype.card G := by
  sorry

theorem all_epochs_bound {G : Type} [Fintype G] (b : ℕ)
    (epochs : Fin (b + 1) → List G) (sizes : ∀ i, (epochs i).length ≤ Fintype.card G) :
    (∑ i, ((epochs i).length - 1)) ≤ (b + 1) * (Fintype.card G - 1) := by
  sorry

end GuideRefinement
