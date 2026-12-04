module

public import LineageMarginals.Defs

set_option autoImplicit false

@[expose] public section

namespace LineageMarginalsChallenge

open LineageMarginals

theorem factor_projection (N : Network) (hN : N.TreeChild) (S : Finset ℕ)
    (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P)
    (mu : Marginals) (hm : feasible N (factorRegions N) S label P mu) :
    ∃ p : PPS, p.feasible N S label false ∧
      (∀ pin ∈ P, p.a pin.1 pin.2.1 = if pin.2.2 then 1 else 0) ∧
      p.objective N S = objective N (factorRegions N) S mu := by
  sorry

theorem deterministic_lift (N : Network) (R : Regions) (hR : R.coversScopes N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin)
    (x : Configuration) (hx : legal N S label P x) :
    ∃ mu, feasible N R S label P mu ∧ objective N R S mu = (globalCost N x : ℚ) := by
  sorry

theorem exact_junction_bound (N : Network) (hN : N.TreeChild) (S : Finset ℕ)
    (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P) (J : Junction) (hj : J.valid N) (q : ℚ) :
    (∃ mu, feasible N J.region S label P mu ∧ objective N J.region S mu ≤ q) ↔
      ∃ x, legal N S label P x ∧ (globalCost N x : ℚ) ≤ q := by
  sorry

theorem home_pin_propagates (N : Network) (hN : N.TreeChild) (J : Junction) (hJ : J.valid N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin) (mu : Marginals)
    (hm : feasible N J.region S label P mu) (p : Pin) (hp : p ∈ P)
    (i : ℕ) (hi : i ∈ J.region.ids) (hv : p.1 ∈ J.region.set i) :
    ∀ x ∈ support S (J.region.set i), ¬pinOK x p → mu i x = 0 := by
  sorry

theorem separator_potential_certificate (J : Junction) (N : Network) (hj : J.valid N)
    (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin) (mu : Marginals)
    (hm : feasible N J.region S label P mu) (message : ℕ → Configuration → ℚ)
    (hmsg : ∀ i ∈ J.region.ids, ∀ x ∈ support S (J.region.set i), 0 < mu i x →
      message i (x.project (J.separator i)) ≤
        (localCost N J.region i x : ℚ) +
        ∑ j ∈ J.children i, message j (x.project (J.separator j))) :
    message J.root ∅ ≤ objective N J.region S mu := by
  sorry

end LineageMarginalsChallenge
