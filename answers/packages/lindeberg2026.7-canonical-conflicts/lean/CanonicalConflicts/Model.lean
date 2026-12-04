import Mathlib

namespace CanonicalConflictsDraft

open Finset

abbrev Label (X : Type*) := {p : Finset X // 0 < p.card ∧ p.card ≤ 2}

abbrev Arc (X : Type*) := Label X × Label X

def Raw {X : Type*} [DecidableEq X] (r : Finset (Arc X)) (p q : Label X) : Prop :=
  (p, q) ∈ r

def Reach {X : Type*} [DecidableEq X] (r : Finset (Arc X)) :=
  Relation.ReflTransGen (Raw r)

def Support {X : Type*} [DecidableEq X] (r : Finset (Arc X)) (p : Label X) : Prop :=
  p.val.card = 1 ∨ (∃ q, Raw r p q) ∨ ∃ q, Raw r q p

def Candidate {X : Type*} [DecidableEq X] (r : Finset (Arc X))
    (s : Label X → Label X → Prop) : Prop :=
  (∀ p q, Raw r p q → s p q) ∧ Transitive s ∧
  (∀ p, Support r p → s p p) ∧
  ∀ p q, Support r p → (∀ x ∈ p.val, ∃ t, s t q ∧ x ∈ t.val) → s p q

def Plus {X : Type*} [DecidableEq X] (r : Finset (Arc X)) (p q : Label X) : Prop :=
  ∀ s, Candidate r s → s p q

def X1 {X : Type*} [DecidableEq X] (r : Finset (Arc X)) : Prop :=
  ∀ p q, Raw r p q → q.val.card = 1 → p = q

def X2 {X : Type*} [DecidableEq X] (r : Finset (Arc X)) : Prop :=
  ∀ p q, Raw r p q → Plus r q p → Reach r q p

def Admissible {X : Type*} [DecidableEq X] (r : Finset (Arc X)) : Prop :=
  X1 r ∧ X2 r

noncomputable def CanonicalKept {X : Type*} [DecidableEq X]
    (r : Finset (Arc X)) : Finset (Arc X) := by
  classical
  exact r.filter fun e => Plus r e.2 e.1 → Reach r e.2 e.1

def CanonicalRealizes {X : Type*} [DecidableEq X]
    (r s : Finset (Arc X)) : Prop :=
  s ⊆ r ∧ ∀ p q, Raw s p q → (Reach s q p ↔ Plus r q p)

def ProofCore {X : Type*} [DecidableEq X]
    (r c : Finset (Arc X)) (e : Arc X) : Prop :=
  c ⊆ r ∧ e ∈ c ∧
    ((e.1 ≠ e.2 ∧ e.2.val.card = 1) ∨
      (Plus c e.2 e.1 ∧ ¬ Reach r e.2 e.1))

end CanonicalConflictsDraft
