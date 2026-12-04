import Mathlib

namespace AnchoredHybridsDraft

open Finset

structure DAG (V : Type*) [DecidableEq V] where
  arcs : Finset (V × V)
  acyclic : ∀ v, ¬ Relation.TransGen (fun a b => (a, b) ∈ arcs) v v

def Edge {V : Type*} [DecidableEq V] (g : DAG V) (a b : V) : Prop :=
  (a, b) ∈ g.arcs

def Descends {V : Type*} [DecidableEq V] (g : DAG V) :=
  Relation.ReflTransGen (Edge g)

def Leaf {V : Type*} [DecidableEq V] (g : DAG V) (v : V) : Prop :=
  ∀ w, ¬ Edge g v w

def Rooted {V : Type*} [DecidableEq V] (g : DAG V) : Prop :=
  ∃ r, ∀ v, Descends g r v

def Hybrid {V : Type*} [DecidableEq V] (g : DAG V) (v : V) : Prop :=
  1 < (g.arcs.filter fun e => e.2 = v).card

noncomputable def HybridCount {V : Type*} [Fintype V] [DecidableEq V] (g : DAG V) : Nat := by
  classical
  exact (univ.filter fun v => Hybrid g v).card

def IsLCA {V : Type*} [DecidableEq V] (g : DAG V) (a b c : V) : Prop :=
  Descends g c a ∧ Descends g c b ∧
    ∀ u, Descends g u a → Descends g u b → Descends g u c

abbrev LeafLabel (I X : Type*) := X ⊕ (I × Bool)

def Principal {I : Type*} [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I]
    (i : I) : Finset I :=
  univ.filter fun j => i ≤ j

def ForestOrder (I : Type*) [PartialOrder I] : Prop :=
  ∀ i j k : I, i ≤ j → i ≤ k → j ≤ k ∨ k ≤ j

def AllIncomparable (I : Type*) [PartialOrder I] : Prop :=
  ∀ i j : I, i ≤ j → i = j

def Upward {I : Type*} [DecidableEq I] [PartialOrder I] (s : Finset I) : Prop :=
  ∀ i ∈ s, ∀ j, i ≤ j → j ∈ s

def Augmented {I X : Type*} [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I]
    (m : X → Finset I) : LeafLabel I X → Finset I
  | .inl x => m x
  | .inr a => Principal a.1

def RealizesAnchored {I X V : Type*} [Fintype I] [DecidableEq I]
    [PartialOrder I] [DecidableLE I] [DecidableEq V]
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V) : Prop :=
  (∀ v, Leaf g v ↔ ∃ x, leaf x = v) ∧
  (∀ i j, i < j → Descends g (row j) (row i)) ∧
  ∀ i,
    IsLCA g (leaf (.inr (i, false))) (leaf (.inr (i, true))) (row i) ∧
    ∀ x, if i ∈ Augmented m x then Descends g (row i) (leaf x) ∧ row i ≠ leaf x
      else ∃ c, IsLCA g (leaf (.inr (i, false))) (leaf x) c ∧
        Descends g c (row i) ∧ c ≠ row i

noncomputable def MixedSignatures {I X : Type*}
    [Fintype I] [Fintype X] [DecidableEq I] [PartialOrder I] [DecidableLE I]
    (m : X → Finset I) : Finset (Finset I) := by
  classical
  exact (univ.image m).filter fun s => s.Nonempty ∧ ∀ i, s ≠ Principal i

noncomputable def ActualSignature {I V : Type*}
    [Fintype I] [DecidableEq I] [DecidableEq V]
    (g : DAG V) (row : I ↪ V) (v : V) : Finset I := by
  classical
  exact univ.filter fun i => Descends g (row i) v

def Overlap {I X : Type*} [DecidableEq I] (m : X → Finset I) (i j : I) : Prop :=
  ∃ x, i ∈ m x ∧ j ∈ m x

noncomputable def BlockBudget {I X : Type*}
    [Fintype I] [Fintype X] [DecidableEq I] [PartialOrder I] [DecidableLE I]
    (m : X → Finset I) : Nat := by
  classical
  exact univ.sup fun i =>
    ((MixedSignatures m).filter
      fun s => ∀ j ∈ s, Relation.ReflTransGen (Overlap m) i j).card

def ConnectedOn {V : Type*} [DecidableEq V] (g : DAG V) (s : Finset V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, Relation.ReflTransGen
    (fun i j => i ∈ s ∧ j ∈ s ∧ (Edge g i j ∨ Edge g j i)) a b

def Biconnected {V : Type*} [DecidableEq V] (g : DAG V) (s : Finset V) : Prop :=
  2 ≤ s.card ∧ ConnectedOn g s ∧ ∀ v ∈ s, ConnectedOn g (s.erase v)

noncomputable def Level {V : Type*} [Fintype V] [DecidableEq V] (g : DAG V) : Nat := by
  classical
  exact (univ.filter (Biconnected g)).sup fun s => (s.filter (Hybrid g)).card

end AnchoredHybridsDraft
