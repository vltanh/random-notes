import FullTreeClosure.Model

namespace FullTreeClosureDraft

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem wide_label_requires_nontrivial_incoming
    (h : Hierarchy X) (arcs : Finset (Comparison X)) (q : Label X)
    (hc : SameClosure h.clusters arcs) (hq : q.val.card = 2)
    (hwide : q.val ∉ h.clusters) :
    ∃ p, p ≠ q ∧ Raw arcs p q := by
  sorry

theorem closure_from_full_masks
    (h : Hierarchy X) (arcs : Finset (Comparison X))
    (hr : ∀ p q, Raw arcs p q → Full h.clusters p q)
    (hs : ∀ p, Supported arcs p)
    (hm : ∀ q c, LeastCluster h.clusters q c →
      ∀ x ∈ c, Seen (Plus arcs) x q) :
    SameClosure h.clusters arcs := by
  sorry

theorem full_tree_generator_lower_bound
    (h : Hierarchy X) (arcs : Finset (Comparison X))
    (hc : SameClosure h.clusters arcs) :
    Budget h ≤ arcs.card := by
  sorry

theorem full_tree_generator_exists
    (h : Hierarchy X) :
    ∃ arcs : Finset (Comparison X),
      Realizes h.clusters arcs ∧ SameClosure h.clusters arcs ∧ arcs.card = Budget h := by
  sorry

theorem pair_cluster_generator_lower_bound
    (rootPair : Label X) (hn : 3 ≤ Fintype.card X) (hp : rootPair.val.card = 2)
    (arcs : Finset (Comparison X))
    (hc : SameClosure (PairClusters rootPair) arcs) :
    (Fintype.card X).choose 2 - 1 ≤ arcs.card := by
  sorry

theorem pair_cluster_generator_exists
    (rootPair : Label X) (hn : 3 ≤ Fintype.card X) (hp : rootPair.val.card = 2) :
    ∃ arcs : Finset (Comparison X),
      Realizes (PairClusters rootPair) arcs ∧ SameClosure (PairClusters rootPair) arcs ∧
        arcs.card = (Fintype.card X).choose 2 - 1 := by
  sorry

end FullTreeClosureDraft
