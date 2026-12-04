import PanelJoining.Model

namespace PanelJoiningDraft

open Finset

theorem joined_projections {Taxon : Type*} [DecidableEq Taxon]
    (P Q a b : Finset Taxon) (aInside : a ⊆ P) (bInside : b ⊆ Q)
    (overlap : Agree a b P Q) :
    (a ∪ b) ∩ P = a ∧ (a ∪ b) ∩ Q = b := by
  sorry

theorem unique_extension_on_union {Taxon : Type*} [DecidableEq Taxon]
    (P Q a b side : Finset Taxon)
    (inside : side ⊆ P ∪ Q) (left : side ∩ P = a) (right : side ∩ Q = b) :
    side = a ∪ b := by
  sorry

theorem join_injective {Taxon : Type*} [DecidableEq Taxon]
    (P Q a b c d : Finset Taxon)
    (aInside : a ⊆ P) (bInside : b ⊆ Q) (cInside : c ⊆ P) (dInside : d ⊆ Q)
    (first : Agree a b P Q) (second : Agree c d P Q) (same : a ∪ b = c ∪ d) :
    a = c ∧ b = d := by
  sorry

theorem exact_overlap_key {Taxon : Type*} [DecidableEq Taxon]
    (P Q a b : Finset Taxon) (aInside : a ⊆ P) (bInside : b ⊆ Q) :
    Agree a b P Q ↔ a ∩ Q = b ∩ P := by
  sorry

theorem product_grid_order (a b : ℕ → ℕ)
    (row : Antitone a) (column : Antitone b)
    (i j iNext jNext : ℕ) (iOrder : i ≤ iNext) (jOrder : j ≤ jNext) :
    a iNext * b jNext ≤ a i * b j := by
  sorry

theorem new_transition_touches_new_cluster {Taxon : Type*} [DecidableEq Taxon]
    (old expanded : Set (Finset Taxon)) (parent a b : Finset Taxon)
    (newValid : Valid expanded parent a b) (oldInvalid : ¬ Valid old parent a b) :
    parent ∉ old ∨ a ∉ old ∨ b ∉ old := by
  sorry

theorem missing_child_recovered_by_difference {Taxon : Type*} [DecidableEq Taxon]
    (old expanded : Set (Finset Taxon)) (parent a b : Finset Taxon)
    (valid : Valid expanded parent a b) :
    parent \ a = b ∧ parent \ b = a := by
  sorry

theorem old_score_cannot_drop {Tree : Type*}
    (old expanded : Set Tree) (score : Tree → ℕ) (a b : Tree)
    (nested : old ⊆ expanded) (oldBest : Optimal old score a)
    (newBest : Optimal expanded score b) :
    score a ≤ score b := by
  sorry

theorem combined_failure_bound (candidates quartets failure : ℝ)
    (n m : ℕ) (r p g : ℝ)
    (missing : candidates ≤ 2 * ((n - 3 : ℕ) : ℝ) * Real.exp (-r * p))
    (counts : quartets ≤ 2 * (n.choose 4 : ℝ) * Real.exp (-(m : ℝ) * g ^ 2 / 2))
    (unionBound : failure ≤ candidates + quartets) :
    failure ≤ 2 * ((n - 3 : ℕ) : ℝ) * Real.exp (-r * p) +
      2 * (n.choose 4 : ℝ) * Real.exp (-(m : ℝ) * g ^ 2 / 2) := by
  sorry

end PanelJoiningDraft
