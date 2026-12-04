import GuideRefinement.Main

open scoped BigOperators

namespace GuideRefinement

theorem passes_lower_threshold {C : Type} (confidence : C → ℚ) {s t : ℚ}
    (hs : s ≤ t) (h : passes confidence t) : passes confidence s := by
  intro column
  exact le_trans hs (h column)

theorem exact_margin {B G : Type} [Fintype B] (M : Model B G) (u v : G) :
    (∀ scenario, margin M u v ≤ improvement M u v scenario) ∧
      ∃ scenario, improvement M u v scenario = margin M u v := by
  -- Sum pointwise lower bounds and select a minimum mask in each finite block.
  sorry

theorem positive_margin_iff {B G : Type} [Fintype B] (M : Model B G) (u v : G) :
    0 < margin M u v ↔ ∀ scenario, 0 < improvement M u v scenario := by
  obtain ⟨bound, witness⟩ := exact_margin M u v
  constructor
  · intro hp scenario
    exact lt_of_lt_of_le hp (bound scenario)
  · intro hp
    obtain ⟨scenario, eq⟩ := witness
    rw [← eq]
    exact hp scenario

theorem margins_compose {B G : Type} [Fintype B] (M : Model B G) (u v w : G) :
    margin M u v + margin M v w ≤ margin M u w := by
  -- Use the two lower bounds at a minimizing scenario for u versus w.
  sorry

theorem frozen_epoch_bound {B G : Type} [Fintype B] [Fintype G]
    (M : Model B G) (moves : List G)
    (steps : moves.IsChain (fun a b => 0 < margin M a b)) :
    moves.length ≤ Fintype.card G := by
  -- A fixed scenario witnesses strict descent of one integer score along the list.
  sorry

theorem all_epochs_bound {G : Type} [Fintype G] (b : ℕ)
    (epochs : Fin (b + 1) → List G) (sizes : ∀ i, (epochs i).length ≤ Fintype.card G) :
    (∑ i, ((epochs i).length - 1)) ≤ (b + 1) * (Fintype.card G - 1) := by
  -- Bound each summand by the maximum number of moves within one epoch.
  sorry

end GuideRefinement
