import CanonicalConflicts.Model

namespace CanonicalConflictsDraft

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem canonical_kept_is_greatest (r : Finset (Arc X)) (hx : X1 r) :
    CanonicalRealizes r (CanonicalKept r) ∧
      ∀ s, CanonicalRealizes r s → s ⊆ CanonicalKept r := by
  sorry

theorem no_new_leaf_at_source (r : Finset (Arc X)) (hx : X1 r) (p q : Label X)
    (hs : ∀ t, Raw r t q → t = q) (hc : Plus r p q) :
    p.val ⊆ q.val := by
  sorry

theorem nonempty_canonical_repair (r : Finset (Arc X)) (hx : X1 r) (hr : r.Nonempty) :
    (CanonicalKept r).Nonempty := by
  sorry

theorem one_bridge_gap (m : Nat) (hm : 2 ≤ m) :
    ∃ r : Finset (Arc (Fin (m + 2))),
      r.card = m ∧ X1 r ∧ (CanonicalKept r).card = 1 ∧
      ¬ Admissible r ∧ ∃ e ∈ r, Admissible (r.erase e) := by
  sorry

theorem proof_core_blocks_residual_subsets (r c : Finset (Arc X)) (e : Arc X)
    (hc : ProofCore r c e) :
    ∀ s, s ⊆ r → Admissible s → ¬ c ⊆ s := by
  sorry

theorem fixed_edge_core_exists (r : Finset (Arc X)) (e : Arc X)
    (he : e ∈ r)
    (hb : (e.1 ≠ e.2 ∧ e.2.val.card = 1) ∨
      (Plus r e.2 e.1 ∧ ¬ Reach r e.2 e.1)) :
    ∃ c, ProofCore r c e ∧ ∀ d, d ⊂ c → ¬ ProofCore r d e := by
  sorry

theorem conflict_branch_exact (r c : Finset (Arc X)) (e : Arc X)
    (hc : ProofCore r c e) (k : Nat) :
    (∃ s, s ⊆ r ∧ Admissible s ∧ r.card ≤ s.card + (k + 1)) ↔
      ∃ f ∈ c, ∃ s, s ⊆ r.erase f ∧ Admissible s ∧
        (r.erase f).card ≤ s.card + k := by
  sorry

end CanonicalConflictsDraft
