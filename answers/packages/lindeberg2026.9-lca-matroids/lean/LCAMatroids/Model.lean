import Mathlib

namespace LCAMatroidsDraft

open Finset

abbrev Label (X : Type*) := {p : Finset X // 0 < p.card ∧ p.card ≤ 2}

abbrev Arc (X : Type*) := Label X × Label X

structure View (X V : Type*) [DecidableEq X] [PartialOrder V] where
  leaf : X ↪ V
  leafMinimal : ∀ x v, v ≤ leaf x → v = leaf x
  lca : Label X → Option V
  lcaSpec : ∀ p v, lca p = some v ↔
    (∀ x ∈ p.val, leaf x ≤ v) ∧
      ∀ w, (∀ x ∈ p.val, leaf x ≤ w) → v ≤ w

def Weak {X V : Type*} [DecidableEq X] [PartialOrder V] (G : View X V)
    (p q : Label X) : Prop :=
  ∃ v w, G.lca p = some v ∧ G.lca q = some w ∧ v ≤ w

def Raw {X : Type*} [DecidableEq X] (a : Finset (Arc X)) (p q : Label X) : Prop :=
  (p, q) ∈ a

def Supported {X : Type*} [DecidableEq X] (a : Finset (Arc X)) (p : Label X) : Prop :=
  p.val.card = 1 ∨ (∃ q, Raw a p q) ∨ ∃ q, Raw a q p

def Candidate {X : Type*} [DecidableEq X] (a : Finset (Arc X))
    (rel : Label X → Label X → Prop) : Prop :=
  (∀ p q, Raw a p q → rel p q) ∧ Transitive rel ∧
  (∀ p, Supported a p → rel p p) ∧
  ∀ p q, Supported a p →
    (∀ x ∈ p.val, ∃ r, rel r q ∧ x ∈ r.val) → rel p q

def Plus {X : Type*} [DecidableEq X] (a : Finset (Arc X)) (p q : Label X) : Prop :=
  ∀ rel, Candidate a rel → rel p q

def SameClosure {X : Type*} [DecidableEq X] (a b : Finset (Arc X)) : Prop :=
  ∀ p q, Plus a p q ↔ Plus b p q

def Realizes {X V : Type*} [DecidableEq X] [PartialOrder V] (G : View X V)
    (a : Finset (Arc X)) : Prop :=
  (∀ p, Supported a p → ∃ v, G.lca p = some v) ∧
    ∀ p q, Raw a p q →
      Weak G p q ∧ (Relation.ReflTransGen (Raw a) q p ↔ Weak G q p)

def Generator {X V : Type*} [DecidableEq X] [PartialOrder V] (G : View X V)
    (ground a : Finset (Arc X)) : Prop :=
  a ⊆ ground ∧ SameClosure ground a ∧ Realizes G a

def Minimal {X V : Type*} [DecidableEq X] [PartialOrder V] (G : View X V)
    (ground a : Finset (Arc X)) : Prop :=
  Generator G ground a ∧ ∀ b, b ⊂ a → ¬ Generator G ground b

def Exchange {X V : Type*} [DecidableEq X] [PartialOrder V] (G : View X V)
    (ground : Finset (Arc X)) : Prop :=
  ∀ a b, Minimal G ground a → Minimal G ground b →
    ∀ e ∈ a \ b, ∃ f ∈ b \ a, Minimal G ground (insert f (a.erase e))

def PairIncomparable {X V : Type*} [DecidableEq X] [PartialOrder V]
    (G : View X V) : Prop :=
  ∀ p q : Label X, p.val.card = 2 → q.val.card = 2 → p ≠ q → ¬ Weak G p q

def Column {X : Type*} [DecidableEq X] (a : Finset (Arc X)) (q : Label X) :=
  a.filter fun e => e.2 = q

def External {X : Type*} [DecidableEq X] (a : Finset (Arc X)) (q : Label X) :=
  (Column a q).filter fun e => e.1.val.card = 1 ∧ ¬ e.1.val ⊆ q.val

def PartitionBasis {X : Type*} [DecidableEq X] (ground a : Finset (Arc X)) : Prop :=
  a ⊆ ground ∧ (∀ e ∈ a, e.2.val.card = 2) ∧
    ∀ q : Label X, q.val.card = 2 →
      if (External ground q).Nonempty then Column a q = External ground q
      else (Column a q).card = min 1 (Column ground q).card

end LCAMatroidsDraft
