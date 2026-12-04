import TripleImage

open TripleImage

namespace TripleImageChallenge

theorem candidate_from_one_seed {X : Type} (R : TripleTable X) (Y W : Set X)
    (a b c : X) (hc : c ∈ W) (hW : candidateFirstTwo R Y W a b) :
    W = seedCandidate R Y a b c := by
  sorry

theorem replay_rows_complete {X : Type}
    (old new expected : Set (X × X × X)) (b : X)
    (hold : ∀ row, ¬ tableEntryContains row b → (row ∈ old ↔ row ∈ expected))
    (hpreserve : ∀ row, ¬ tableEntryContains row b → (row ∈ new ↔ row ∈ old))
    (hadded : ∀ row, tableEntryContains row b → (row ∈ new ↔ row ∈ expected)) :
    new = expected := by
  sorry

theorem forgetting_frontier_vertex {X : Type} (order : X → ℕ)
    (discarded active next : Set X) (removed : X)
    (h : earlierThanActive order discarded active) (hm : removed ∈ active)
    (hmin : ∀ v ∈ active, v ≠ removed → order removed < order v)
    (hnext : ∀ v ∈ next, order removed < order v) :
    earlierThanActive order (insert removed discarded)
      ((active \ {removed}) ∪ next) := by
  sorry

theorem forced_visibility_arc {X : Type} (arcs : Set (X × X))
    (visibility : X → Set X) (W : Set X) (p v : X)
    (hsingle : ∀ w, visibility w = W ↔ w = v)
    (hincoming : ∀ u, (u,v) ∈ arcs ↔ u = p) :
    ∃! edge : X × X, edge ∈ arcs ∧ visibility edge.2 = W := by
  sorry

end TripleImageChallenge
