import SparseTriples.Defs

namespace SparseTriplesChallenge
open SparseTriples

/-- The arithmetic step after suppressing the unary vertices in Lemma 1. -/
theorem forest_capacity (n r : ℕ) (components : r + 1 ≤ n)
    (capacity : 2 * r ≤ 2 * (n - (r + 1))) :
    r ≤ (n - 1) / 2 := by
  sorry

/-- The positive witness equivalence on a finite, topologically ordered graph. -/
theorem routes_iff_embedding {k : ℕ} (E : Digraph k) (root a b c : Fin k)
    (ordered : ∀ u v, E u v → u < v)
    (rooted : ∀ v, ∃ p, DirectedPath E root v p)
    (terminal : ∀ v, ¬ E a v ∧ ¬ E b v ∧ ¬ E c v)
    (distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    RouteWitness E root a b c ↔ Embeds E a b c := by
  sorry

/-- Enlarging the selected arc set preserves a forbidden embedding. -/
theorem embedding_cut_sound {k : ℕ} (E F : Digraph k) (a b c : Fin k)
    (included : ∀ u v, E u v → F u v) (witness : Embeds E a b c) :
    Embeds F a b c := by
  sorry

/-- Unknown-row probing suffices once the full-support map is injective. -/
theorem alternative_changes_unknown {W T : Type} (support : W → Set T)
    (injective : Function.Injective support) (P M : Set T) (x y : W)
    (hx : Fits P M (support x)) (hy : Fits P M (support y)) (hne : x ≠ y) :
    ∃ t, t ∉ P ∧ t ∉ M ∧ ¬ (t ∈ support x ↔ t ∈ support y) := by
  sorry

end SparseTriplesChallenge
