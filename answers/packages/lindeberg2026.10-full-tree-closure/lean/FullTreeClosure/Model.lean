import Mathlib

namespace FullTreeClosureDraft

open Finset

abbrev Label (X : Type*) := {p : Finset X // 0 < p.card ∧ p.card ≤ 2}

abbrev Comparison (X : Type*) := Label X × Label X

def diagonal {X : Type*} [DecidableEq X] (x : X) : Label X :=
  ⟨{x}, by simp⟩

structure Hierarchy (X : Type*) [Fintype X] [DecidableEq X] where
  clusters : Finset (Finset X)
  hasTop : univ ∈ clusters
  hasSingleton : ∀ x : X, {x} ∈ clusters
  nonempty : ∀ a ∈ clusters, a.Nonempty
  laminar : ∀ a ∈ clusters, ∀ b ∈ clusters,
    a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def LeastCluster {X : Type*} [DecidableEq X]
    (clusters : Finset (Finset X)) (p : Label X) (c : Finset X) : Prop :=
  c ∈ clusters ∧ p.val ⊆ c ∧ ∀ d ∈ clusters, p.val ⊆ d → c ⊆ d

def Full {X : Type*} [DecidableEq X] (clusters : Finset (Finset X))
    (p q : Label X) : Prop :=
  ∃ a b, LeastCluster clusters p a ∧ LeastCluster clusters q b ∧ a ⊆ b

def Raw {X : Type*} [DecidableEq X] (arcs : Finset (Comparison X))
    (p q : Label X) : Prop :=
  (p, q) ∈ arcs

def Supported {X : Type*} [DecidableEq X] (arcs : Finset (Comparison X))
    (p : Label X) : Prop :=
  p.val.card = 1 ∨ (∃ q, Raw arcs p q) ∨ ∃ q, Raw arcs q p

def Seen {X : Type*} (rel : Label X → Label X → Prop)
    (x : X) (q : Label X) : Prop :=
  ∃ p, rel p q ∧ x ∈ p.val

def Candidate {X : Type*} [DecidableEq X] (arcs : Finset (Comparison X))
    (rel : Label X → Label X → Prop) : Prop :=
  (∀ p q, Raw arcs p q → rel p q) ∧ Transitive rel ∧
  (∀ p, Supported arcs p → rel p p) ∧
  ∀ p q, Supported arcs p → (∀ x ∈ p.val, Seen rel x q) → rel p q

def Plus {X : Type*} [DecidableEq X] (arcs : Finset (Comparison X))
    (p q : Label X) : Prop :=
  ∀ rel, Candidate arcs rel → rel p q

def SameClosure {X : Type*} [DecidableEq X] (clusters : Finset (Finset X))
    (arcs : Finset (Comparison X)) : Prop :=
  ∀ p q, Plus arcs p q ↔ Full clusters p q

def Realizes {X : Type*} [DecidableEq X] (clusters : Finset (Finset X))
    (arcs : Finset (Comparison X)) : Prop :=
  (∀ p, Supported arcs p → ∃ c, LeastCluster clusters p c) ∧
  ∀ p q, Raw arcs p q →
    Full clusters p q ∧
    (Relation.ReflTransGen (Raw arcs) q p ↔ Full clusters q p)

def Budget {X : Type*} [Fintype X] [DecidableEq X]
    (h : Hierarchy X) : Nat :=
  if Fintype.card X = 2 then 1 else
    (Fintype.card X).choose 2 - (h.clusters.filter fun c => c.card = 2).card

noncomputable def PairClusters {X : Type*} [Fintype X] [DecidableEq X]
    (rootPair : Label X) : Finset (Finset X) :=
  insert univ ((univ : Finset (Finset X)).filter
    fun p => p.card = 1 ∨ p.card = 2 ∧ p ≠ rootPair.val)

end FullTreeClosureDraft
