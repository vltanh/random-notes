module

public import SignedParsimony.Defs

set_option autoImplicit false

@[expose] public section

namespace SignedParsimonyChallenge

open SignedParsimony

theorem exact_boundary_tables (N : Network) (hN : SemiSimplex N) (S : Finset ℕ)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ S)
    (x : Character) (hx : rootedLabeling N S label x) :
    ∃ V : ℕ → ℕ → ℕ → ℕ, BoundaryTables N S label V ∧
      attainableMinimum (fun A => validLineage N S label A ∧ agreement N x A)
        (ppsCost N) (rootCost N x + tableCost N V x) := by
  sorry

theorem binary_boundary_table (N : Network) (hN : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    BoundaryTables N binaryStates label (binaryTable N label) := by
  sorry

theorem binary_signed_exact (N : Network) (hN : SemiSimplex N) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) (x : Assignment) :
    ∃ minimum : ℕ,
      attainableMinimum
        (fun A => validLineage N binaryStates label A ∧ agreement N (completeBits N label x) A)
        (ppsCost N) minimum ∧
      (signedReduction N label).eval x = 2 * (minimum : ℤ) := by
  sorry

theorem balanced_iff_metric_representation (E : Energy) :
    Balanced E ↔ MetricRepresentation E := by
  sorry

theorem branch_on_balance_deletion (E : Energy) (D : Finset Arc) (hD : D ⊆ E.edges)
    (hbalance : Balanced (removeEdges E D)) :
    ∃ U : Finset ℕ, U ⊆ E.vertices ∧ U.card ≤ D.card ∧
      ∀ pinned : Assignment, ∃ H : Energy, Balanced H ∧ H.vertices = E.vertices \ U ∧
        ∀ x, agreeOn U x pinned → E.eval x = H.eval x := by
  sorry

theorem negative_pairs_matching (N : Network) (hs : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    let E := signedReduction N label
    ∀ e ∈ E.edges, E.weight e < 0 → ∀ f ∈ E.edges, E.weight f < 0 →
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f := by
  sorry

theorem normal_unbalanced (N : Network) (hn : N.Normal) (hs : SemiSimplex N)
    (hr : N.reticulations.Nonempty) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    ¬ Balanced (signedReduction N label) := by
  sorry

end SignedParsimonyChallenge
