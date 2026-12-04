import Mathlib

namespace TreeThresholdsDraft

open Finset

abbrev Label (X : Type*) := {p : Finset X // 0 < p.card ∧ p.card ≤ 2}

abbrev Arc (X : Type*) := Label X × Label X

structure Input (X : Type*) [DecidableEq X] where
  raw : Finset (Arc X)
  incomparable : Finset (Arc X)
  comparable : Finset (Arc X)

def Raw {X : Type*} [DecidableEq X] (i : Input X) (p q : Label X) : Prop :=
  (p, q) ∈ i.raw

def Returning {X : Type*} [DecidableEq X] (i : Input X) (p q : Label X) : Prop :=
  Relation.ReflTransGen (Raw i) q p

structure RankedTree (X : Type*) [Fintype X] [DecidableEq X] where
  clusters : Finset (Finset X)
  rank : Finset X → Nat
  hasRoot : univ ∈ clusters
  nonempty : ∀ c ∈ clusters, c.Nonempty
  singletonLeaf : ∀ x, {x} ∈ clusters ∧ rank {x} = 0
  laminar : ∀ a ∈ clusters, ∀ b ∈ clusters, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b
  rankStrictlyIncreases : ∀ a ∈ clusters, ∀ b ∈ clusters, a ⊂ b → rank a < rank b

def LeastCluster {X : Type*} [Fintype X] [DecidableEq X] (t : RankedTree X)
    (p : Label X) (c : Finset X) : Prop :=
  c ∈ t.clusters ∧ p.val ⊆ c ∧
    ∀ k ∈ t.clusters, p.val ⊆ k → c ⊆ k

def WeakTree {X : Type*} [Fintype X] [DecidableEq X] (t : RankedTree X)
    (p q : Label X) : Prop :=
  ∃ a b, LeastCluster t p a ∧ LeastCluster t q b ∧ a ⊆ b

def SatisfiesTree {X : Type*} [Fintype X] [DecidableEq X] (i : Input X)
    (t : RankedTree X) : Prop :=
  (∀ p q, Raw i p q → WeakTree t p q ∧ (WeakTree t q p ↔ Returning i p q)) ∧
  (∀ p q, (p, q) ∈ i.incomparable → ¬ WeakTree t p q ∧ ¬ WeakTree t q p) ∧
  ∀ p q, (p, q) ∈ i.comparable → WeakTree t p q ∨ WeakTree t q p

def DistanceOfLabel {X : Type*} (d : X → X → Nat) (p : Label X) : Nat :=
  p.val.sup fun x => p.val.sup fun y => d x y

def Ultrametric {X : Type*} (d : X → X → Nat) (h : Nat) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y, x ≠ y → 0 < d x y ∧ d x y ≤ h) ∧
  ∀ x y z, d x z ≤ max (d x y) (d y z)

def WeakDistance {X : Type*} (d : X → X → Nat) (p q : Label X) : Prop :=
  DistanceOfLabel d p ≤ DistanceOfLabel d q ∧
    ∀ x ∈ p.val, ∀ y ∈ q.val, d x y ≤ DistanceOfLabel d q

def SatisfiesDistance {X : Type*} [DecidableEq X] (i : Input X) (d : X → X → Nat) : Prop :=
  (∀ p q, Raw i p q → WeakDistance d p q ∧
    (Returning i p q → DistanceOfLabel d p = DistanceOfLabel d q) ∧
    (¬ Returning i p q → DistanceOfLabel d p < DistanceOfLabel d q)) ∧
  (∀ p q, (p, q) ∈ i.incomparable →
    ∀ x ∈ p.val, ∀ y ∈ q.val, max (DistanceOfLabel d p) (DistanceOfLabel d q) < d x y) ∧
  ∀ p q, (p, q) ∈ i.comparable → WeakDistance d p q ∨ WeakDistance d q p

abbrev Thresholds (X : Type*) := Nat → X → X → Prop

def At {X : Type*} (e : Thresholds X) (t : Nat) (p : Label X) : Prop :=
  ∀ x ∈ p.val, ∀ y ∈ p.val, e t x y

def ThresholdLaws {X : Type*} (e : Thresholds X) (h : Nat) : Prop :=
  (∀ x y, e 0 x y ↔ x = y) ∧ (∀ x y, e h x y) ∧
  (∀ t, Equivalence (e t)) ∧ ∀ t x y, e t x y → e (t + 1) x y

def ThresholdConstraints {X : Type*} [DecidableEq X] (i : Input X)
    (e : Thresholds X) : Prop :=
  (∀ p q, Raw i p q →
    (∀ t, At e t q → ∀ x ∈ p.val, ∀ y ∈ q.val, e t x y) ∧
    (Returning i p q → ∀ t, At e t p → At e t q) ∧
    (¬ Returning i p q → ¬ At e 0 q ∧ ∀ t, At e (t + 1) q → At e t p)) ∧
  (∀ p q, (p, q) ∈ i.incomparable → ∀ x ∈ p.val, ∀ y ∈ q.val,
    ¬ e 0 x y ∧ ∀ t, e (t + 1) x y → At e t p ∧ At e t q) ∧
  ∀ p q, (p, q) ∈ i.comparable → ∀ t, At e t p → At e t q →
    ∀ x ∈ p.val, ∀ y ∈ q.val, e t x y

def OfDistance {X : Type*} (d : X → X → Nat) : Thresholds X :=
  fun t x y => d x y ≤ t

def Greatest {X : Type*} [DecidableEq X] (i : Input X) (h : Nat)
    (d : X → X → Nat) : Prop :=
  Ultrametric d h ∧ SatisfiesDistance i d ∧
    ∀ e, Ultrametric e h → SatisfiesDistance i e → ∀ x y, e x y ≤ d x y

end TreeThresholdsDraft
