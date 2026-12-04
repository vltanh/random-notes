import LCAMatroids.Model

namespace LCAMatroidsDraft

open Finset

variable {X V W : Type*} [DecidableEq X] [PartialOrder V] [PartialOrder W]

theorem same_closure_realizes_in_ground_view
    (G : View X V) (H : View X W) (ground sub : Finset (Arc X))
    (hground : Realizes G ground) (hsub : sub ⊆ ground)
    (hsame : SameClosure ground sub) (hreal : Realizes H sub) :
    Realizes G sub := by
  sorry

theorem incomparable_partition_bases
    (G : View X V) (ground sub : Finset (Arc X))
    (hg : Realizes G ground) (hi : PairIncomparable G) :
    Minimal G ground sub ↔ PartitionBasis ground sub := by
  sorry

theorem strict_pair_obstruction
    (G : View X V) (p q : Label X)
    (hp : p.val.card = 2) (hq : q.val.card = 2)
    (hforward : Weak G p q) (hback : ¬ Weak G q p) :
    ∃ ground a b : Finset (Arc X), Realizes G ground ∧
      Minimal G ground a ∧ Minimal G ground b ∧ a.card = 1 ∧ 1 < b.card := by
  sorry

theorem equal_pair_obstruction
    (G : View X V) (p q : Label X)
    (hp : p.val.card = 2) (hq : q.val.card = 2) (hneq : p ≠ q)
    (hforward : Weak G p q) (hback : Weak G q p) :
    ∃ ground : Finset (Arc X), Realizes G ground ∧ ¬ Exchange G ground := by
  sorry

theorem lca_matroid_characterization (G : View X V) :
    (∀ ground : Finset (Arc X), Realizes G ground → Exchange G ground)
      ↔ PairIncomparable G := by
  sorry

theorem arbitrary_size_positive_networks [Fintype X] (hn : 3 ≤ Fintype.card X) :
    ∃ G : View X (Finset X),
      PairIncomparable G ∧
        ∀ p : Label X, ∃ v, G.lca p = some v := by
  sorry

end LCAMatroidsDraft
