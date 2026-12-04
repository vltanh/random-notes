import OrdinalLCA.Defs

namespace OrdinalLCAChallenge
open OrdinalLCA
open scoped BigOperators

/-- Counting the positive indegree excess of a converging path union. -/
theorem merge_mass {m w : ℕ} (degree : Fin m → ℕ)
    (hsources : (Finset.univ.filter fun v => degree v = 0).card = w)
    (hedges : (∑ v, degree v) = m - 1) (hnonempty : 0 < m) :
    (∑ v, (degree v - 1)) = w - 1 := by
  sorry

/-- Adjacent layer intervals can share only the chosen lower source. -/
theorem adjacent_interval_endpoint {V : Type} [PartialOrder V] (layer : Set V)
    (antichain : ∀ a ∈ layer, ∀ b ∈ layer, a ≤ b → a = b)
    (target v : V) (target_mem : target ∈ layer)
    (upper : target ≤ v) (lower : ∃ a ∈ layer, v ≤ a) :
    v = target := by
  sorry

/-- Distinct witnesses for each nonfinal merge yield the additive leaf budget. -/
theorem guard_budget {h g : ℕ} (width : Fin h → ℕ)
    (assigned : (Σ i : Fin h, Fin (width i - 2)) ↪ Fin g) :
    guardBound width ≤ g := by
  sorry

/-- The exact binary normal extra-leaf threshold of Theorem 1. -/
theorem native_normal_iff_guards {h g : ℕ} (width : Fin h → ℕ)
    (nonempty : 0 < h) (positive : ∀ i, 0 < width i) :
    NativeNormal width g ↔ guardBound width ≤ g := by
  sorry

end OrdinalLCAChallenge
