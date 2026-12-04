import Regularization.Model

namespace RegularizationDraft

open Finset

theorem anchored_comparison_equivalence {Leaf : Type*} [DecidableEq Leaf]
    (table : MaskTable Leaf) (valid : Closed table)
    (p q : PairMask Leaf) (a b : Finset Leaf)
    (hp : table p = some a) (hq : table q = some b) :
    p.val ⊆ b ↔ a ⊆ b := by
  sorry

theorem sparse_observation_forces_mask_containment {Leaf : Type*} [DecidableEq Leaf]
    (table : MaskTable Leaf) (p q : PairMask Leaf)
    (comparison : Sparse table p q) (target : Finset Leaf)
    (hq : table q = some target) :
    p.val ⊆ target := by
  sorry

theorem horn_closed_under_intersection {Leaf : Type*} [DecidableEq Leaf]
    (table : MaskTable Leaf) (a b : Finset Leaf)
    (ha : Obeys table a) (hb : Obeys table b) :
    Obeys table (a ∩ b) := by
  sorry

theorem least_horn_mask {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (constraints : MaskTable Leaf) (seed target : Finset Leaf)
    (contains : seed ⊆ target) (valid : Obeys constraints target) :
    CloseWith (Obeys constraints) seed ⊆ target := by
  sorry

theorem one_extra_rule_closure {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (table : MaskTable Leaf) (premise : PairMask Leaf) (x : Leaf)
    (old : Finset Leaf) (closed : Obeys table old) :
    CloseWith (Enable table premise x) old =
      if premise.val ⊆ old then CloseWith (Obeys table) (insert x old) else old := by
  classical
  sorry

theorem changed_mask_contains_new_leaf {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (table : MaskTable Leaf) (p : PairMask Leaf) (x : Leaf)
    (old : Finset Leaf) (closed : Obeys table old)
    (changed : CloseWith (Enable table p x) old ≠ old) :
    x ∈ CloseWith (Enable table p x) old := by
  sorry

theorem unsupported_pair_mask_is_new {Leaf : Type*} [DecidableEq Leaf]
    (table : MaskTable Leaf) (p : PairMask Leaf)
    (valid : Anchored table) (unsupported : table p = none) :
    p.val ∉ ClusterFamily table := by
  sorry

theorem new_leaf_removes_old_cluster {Leaf : Type*} [DecidableEq Leaf]
    (table expanded : MaskTable Leaf) (old : Finset Leaf) (x : Leaf)
    (old_size : 2 ≤ old.card) (fresh : x ∉ old)
    (same : SameSupport table expanded)
    (originalsChange : ∀ p, table p = some old → expanded p ≠ some old)
    (changedContains : ∀ p a b, table p = some a → expanded p = some b →
      a ≠ b → x ∈ b) :
    old ∉ ClusterFamily expanded := by
  sorry

theorem missing_support_invisible_iff {Leaf : Type*} [DecidableEq Leaf]
    (table : MaskTable Leaf) (p : PairMask Leaf)
    (valid : Anchored table) (missing : table p = none) :
    let next := fun q => if q = p then some p.val else table q
    (∀ q r, Sparse next q r ↔ Sparse table q r) ↔
      ∀ q b, table q = some b → (p.val ∩ q.val).card = 1 → ¬ p.val ⊆ b := by
  classical
  sorry

theorem same_support_and_masks_fix_cluster_family {Leaf : Type*} [DecidableEq Leaf]
    (first second : MaskTable Leaf)
    (same : SameSupport first second)
    (sameMask : ∀ p a b, first p = some a → second p = some b → a = b) :
    ClusterFamily first = ClusterFamily second := by
  sorry


theorem exact_sparse_uniqueness_criterion
    {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop) (least : MaskTable Leaf)
    (leastValid : ExactView view least)
    (forced : ∀ other, ExactView view other → ∀ q a, least q = some a →
      ∃ b, other q = some b ∧ a ⊆ b) :
    (∀ other, ExactView view other → ClusterFamily other = ClusterFamily least) ↔
      (∀ p, least p = none → ¬ ExactView view (AddSupport least p)) ∧
      (∀ p a x, least p = some a → x ∉ a → ¬ ExactView view (Expand least p x)) := by
  sorry

end RegularizationDraft
