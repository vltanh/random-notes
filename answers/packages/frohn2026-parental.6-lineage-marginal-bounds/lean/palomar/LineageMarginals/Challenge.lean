module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
Both the lifted marginals and the native PPS rows use rational variables.
Lineage configurations are finite sets of vertex-state pairs. -/

set_option autoImplicit false

@[expose] public section

namespace LineageMarginals

abbrev Arc := ℕ × ℕ

structure Network where
  root : ℕ
  arcs : Finset Arc
  deriving DecidableEq

def Network.nodes (N : Network) : Finset ℕ :=
  insert N.root ((N.arcs.image Prod.fst) ∪ (N.arcs.image Prod.snd))

def Network.parents (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.2 = v).image Prod.fst

def Network.children (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.1 = v).image Prod.snd

def Network.inDegree (N : Network) (v : ℕ) : ℕ := (N.parents v).card

def Network.outDegree (N : Network) (v : ℕ) : ℕ := (N.children v).card

def Network.leaves (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.outDegree v = 0

def Network.reticulations (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.inDegree v = 2

def arcRel (A : Finset Arc) (u v : ℕ) : Prop := (u, v) ∈ A

def Network.Binary (N : Network) : Prop :=
  N.inDegree N.root = 0 ∧
  (N.outDegree N.root = 2 ∨ N.nodes = {N.root}) ∧
  (∀ v, ¬ Relation.TransGen (arcRel N.arcs) v v) ∧
  (∀ v ∈ N.nodes, v ≠ N.root →
    (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 2 ∧ N.outDegree v = 1))

def Network.TreeChild (N : Network) : Prop :=
  N.Binary ∧
    ∀ v ∈ N.nodes, N.outDegree v ≠ 0 →
      ∃ w ∈ N.children v, N.inDegree w = 1

def Network.internal (N : Network) : Finset ℕ := N.nodes \ N.leaves

def Unit (q : ℚ) : Prop := 0 ≤ q ∧ q ≤ 1

def Bit (q : ℚ) : Prop := q = 0 ∨ q = 1

structure PPS where
  a : ℕ → ℕ → ℚ
  change : ℕ → ℕ → ℚ
  leafChange : ℕ → ℚ

def PPS.mass (p : PPS) (states : Finset ℕ) (v : ℕ) : ℚ :=
  ∑ s ∈ states, p.a v s

def PPS.feasible (p : PPS) (N : Network) (states : Finset ℕ) (label : ℕ → ℕ)
    (integral : Bool) : Prop :=
  (∀ v ∈ N.internal, ∀ s ∈ states, Unit (p.a v s) ∧
    (integral = true → Bit (p.a v s))) ∧
  (∀ v ∈ N.internal.erase N.root,
    p.mass states v ≤ ∑ u ∈ N.parents v, p.mass states u) ∧
  p.mass states N.root ≤ 1 ∧
  (∀ v ∈ N.internal.erase N.root, ∀ s ∈ states,
    Unit (p.change v s) ∧ (integral = true → Bit (p.change v s)) ∧
    p.a v s - (∑ u ∈ N.parents v, p.a u s) ≤ p.change v s) ∧
  (∀ e ∈ N.arcs, e.2 ∈ N.leaves →
    Unit (p.leafChange e.2) ∧ (integral = true → Bit (p.leafChange e.2)) ∧
    1 ≤ p.mass states e.1 ∧ 1 - p.a e.1 (label e.2) ≤ p.leafChange e.2)

def PPS.objective (p : PPS) (N : Network) (states : Finset ℕ) : ℚ :=
  (∑ v ∈ N.internal.erase N.root, ∑ s ∈ states, p.change v s) +
    ∑ v ∈ N.leaves, p.leafChange v

abbrev Configuration := Finset (ℕ × ℕ)
abbrev Pin := ℕ × ℕ × Bool
abbrev Marginals := ℕ → Configuration → ℚ

def Configuration.states (x : Configuration) (v : ℕ) : Finset ℕ :=
  (x.filter fun e => e.1 = v).image Prod.snd

def Configuration.project (x : Configuration) (vs : Finset ℕ) : Configuration :=
  x.filter fun e => e.1 ∈ vs

def support (S B : Finset ℕ) : Finset Configuration := (B.product S).powerset

def scope (N : Network) (v : ℕ) : Finset ℕ := insert v (N.parents v)

def charge (N : Network) (x : Configuration) (v : ℕ) : ℕ :=
  if v = N.root then 0
  else (x.states v \ (N.parents v).biUnion x.states).card

def globalCost (N : Network) (x : Configuration) : ℕ :=
  ∑ v ∈ N.nodes, charge N x v

def pinOK (x : Configuration) (p : Pin) : Prop :=
  (p.2.1 ∈ x.states p.1) ↔ p.2.2 = true

def validPins (N : Network) (S : Finset ℕ) (P : Finset Pin) : Prop :=
  ∀ p ∈ P, p.1 ∈ N.internal ∧ p.2.1 ∈ S

def validNode (N : Network) (label : ℕ → ℕ) (x : Configuration) (v : ℕ) : Prop :=
  (x.states v).Nonempty ∧
  (v = N.root → (x.states v).card = 1) ∧
  (v ∈ N.leaves → x.states v = {label v}) ∧
  (v ≠ N.root → (x.states v).card ≤ ∑ u ∈ N.parents v, (x.states u).card)

def legal (N : Network) (S : Finset ℕ) (label : ℕ → ℕ) (P : Finset Pin)
    (x : Configuration) : Prop :=
  x ∈ support S N.nodes ∧ (∀ v ∈ N.nodes, validNode N label x v) ∧ ∀ p ∈ P, pinOK x p

structure Regions where
  ids : Finset ℕ
  set : ℕ → Finset ℕ
  home : ℕ → ℕ
  links : Finset Arc

def Regions.coversScopes (R : Regions) (N : Network) : Prop :=
  (∀ i ∈ R.ids, R.set i ⊆ N.nodes) ∧
  (∀ v ∈ N.nodes, R.home v ∈ R.ids ∧ scope N v ⊆ R.set (R.home v)) ∧
  ∀ e ∈ R.links, e.1 ∈ R.ids ∧ e.2 ∈ R.ids

def factorRegions (N : Network) : Regions :=
  ⟨N.nodes, scope N, id, (N.nodes.product N.nodes).filter fun e => e.1 < e.2⟩

def localAllowed (N : Network) (label : ℕ → ℕ) (R : Regions) (P : Finset Pin)
    (i : ℕ) (x : Configuration) : Prop :=
  (∀ v ∈ N.nodes, R.home v = i → validNode N label x v) ∧
  ∀ p ∈ P, R.home p.1 = i → pinOK x p

def localCost (N : Network) (R : Regions) (i : ℕ) (x : Configuration) : ℕ :=
  ∑ v ∈ N.nodes.filter (fun v => R.home v = i), charge N x v

def restrictMarginal (S B I : Finset ℕ) (w : Configuration → ℚ)
    (x : Configuration) : ℚ :=
  ∑ y ∈ (support S B).filter (fun y => y.project I = x), w y

def consistent (R : Regions) (S : Finset ℕ) (mu : Marginals) : Prop :=
  ∀ e ∈ R.links, let I := R.set e.1 ∩ R.set e.2
  ∀ x ∈ support S I,
    restrictMarginal S (R.set e.1) I (mu e.1) x =
      restrictMarginal S (R.set e.2) I (mu e.2) x

def feasible (N : Network) (R : Regions) (S : Finset ℕ) (label : ℕ → ℕ)
    (P : Finset Pin) (mu : Marginals) : Prop :=
  (∀ i ∈ R.ids, (∑ x ∈ support S (R.set i), mu i x) = 1) ∧
  (∀ i ∈ R.ids, ∀ x ∈ support S (R.set i),
    0 ≤ mu i x ∧ (¬localAllowed N label R P i x → mu i x = 0)) ∧
  consistent R S mu

def objective (N : Network) (R : Regions) (S : Finset ℕ) (mu : Marginals) : ℚ :=
  ∑ i ∈ R.ids, ∑ x ∈ support S (R.set i), mu i x * (localCost N R i x : ℚ)

def runningIntersection (N : Network) (R : Regions) : Prop :=
  ∀ v ∈ N.nodes, ∀ i ∈ R.ids, ∀ j ∈ R.ids, v ∈ R.set i → v ∈ R.set j →
    Relation.ReflTransGen (fun a b =>
      v ∈ R.set a ∧ v ∈ R.set b ∧ ((a,b) ∈ R.links ∨ (b,a) ∈ R.links)) i j

structure Junction where
  region : Regions
  root : ℕ
  parent : ℕ → ℕ
  depth : ℕ → ℕ

def Junction.valid (J : Junction) (N : Network) : Prop :=
  J.region.coversScopes N ∧ runningIntersection N J.region ∧ J.root ∈ J.region.ids ∧
  (∀ i ∈ J.region.ids.erase J.root,
    J.parent i ∈ J.region.ids ∧ J.depth (J.parent i) < J.depth i) ∧
  J.region.links = (J.region.ids.erase J.root).image (fun i => (J.parent i,i))

def Junction.separator (J : Junction) (i : ℕ) : Finset ℕ :=
  if i = J.root then ∅ else J.region.set i ∩ J.region.set (J.parent i)

def Junction.children (J : Junction) (i : ℕ) : Finset ℕ :=
  (J.region.ids.erase J.root).filter fun j => J.parent j = i

end LineageMarginals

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
