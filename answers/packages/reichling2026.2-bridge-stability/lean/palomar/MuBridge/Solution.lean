module

public import MuBridge.Defs

set_option autoImplicit false

@[expose] public section

namespace MuBridgeChallenge

open MuBridge

open scoped BigOperators

theorem three_leaf_collision :
    phylo (model false) ∧ phylo (model true) ∧
    srv (model false) ∧ srv (model true) ∧
    muRepresentation (model false) = muRepresentation (model true) ∧
    (∃ q, bridgeProfile (model false) q ∧ ¬ bridgeProfile (model true) q) ∧
    (∃ q a, stableReticProfile (model false) q a ∧
      ¬ stableReticProfile (model true) q a) := by
  sorry

theorem two_leaf_recovery {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W]
    (N : Network V X) (M : Network W X) (hN : phylo N) (hM : phylo M)
    (sN : srv N) (sM : srv M) (size : Fintype.card X ≤ 2)
    (equal : muRepresentation N = muRepresentation M) :
    (∀ q, bridgeProfile N q ↔ bridgeProfile M q) ∧
    (∀ q a, stableReticProfile N q a ↔ stableReticProfile M q a) := by
  sorry

theorem independent_collisions {k : ℕ} (hk : 2 ≤ k) (bits bits' : Fin k → Bool) :
    phylo (blocks bits) ∧ srv (blocks bits) ∧
    muRepresentation (blocks bits) = muRepresentation (blocks bits') ∧
    (bits ≠ bits' → ∃ q, ¬ (bridgeProfile (blocks bits) q ↔ bridgeProfile (blocks bits') q)) := by
  sorry

theorem stable_exact_factor {V X : Type} [Fintype V] [DecidableEq V]
    (N : Network V X) (h : phylo N) (v : V) (a : X) :
    pathCount N N.root v * mu N v a ≤ mu N N.root a ∧
    (stable N v a ↔ pathCount N N.root v * mu N v a = mu N N.root a) := by
  sorry

theorem indegree_from_higher_profiles {V X : Type} [Fintype V] [DecidableEq V]
    (N : Network V X) (h : phylo N)
    (visible : ∀ r, retic N r → ∃ a, stable N r a)
    (r : V) (hr : retic N r) (a : X) (ha : stable N r a) :
    mu N N.root a =
      indegree N r * mu N r a +
        ∑ w : V, if retic N w ∧ ltCoord (mu N r) (mu N w)
          then (indegree N w - 1) * mu N w a else 0 := by
  sorry

theorem bridge_balance {V X : Type} [Fintype V] [DecidableEq V]
    (N : Network V X) (h : phylo N) (v : V) (nv : v ≠ N.root)
    (hv : ¬ retic N v) :
    bridge N v ↔ ∀ a, mu N v a =
      (if 0 < mu N v a then 1 else 0) +
        ∑ w : V, if retic N w ∧ ltCoord (mu N w) (mu N v)
          then (indegree N w - 1) * mu N w a else 0 := by
  sorry

end MuBridgeChallenge
