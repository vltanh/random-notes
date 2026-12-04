import Mathlib

namespace MinimumClosureDraft

open Finset

inductive Symbol (Vertex : Type*) where
  | singleton (leaf : Option Vertex)
  | anchored (leaf : Vertex)

def Leaves {Vertex : Type*} [DecidableEq Vertex] : Symbol Vertex → Finset (Option Vertex)
  | .singleton leaf => {leaf}
  | .anchored v => {none, some v}

def Reach {Vertex : Type*} (edges : Vertex → Vertex → Prop) :=
  Relation.ReflTransGen edges

def Incident {Vertex : Type*} (edges : Vertex → Vertex → Prop) (v : Vertex) : Prop :=
  (∃ w, edges v w) ∨ ∃ w, edges w v

def Support {Vertex : Type*} (edges : Vertex → Vertex → Prop) : Symbol Vertex → Prop
  | .singleton _ => True
  | .anchored v => Incident edges v

def Input {Vertex : Type*} (edges : Vertex → Vertex → Prop) :
    Symbol Vertex → Symbol Vertex → Prop
  | .anchored i, .anchored j => edges i j
  | _, _ => False

def CrossConsistent {Vertex : Type*} [DecidableEq Vertex] (edges : Vertex → Vertex → Prop)
    (rel : Symbol Vertex → Symbol Vertex → Prop) : Prop :=
  ∀ source target, Support edges source →
    (∀ leaf ∈ Leaves source, ∃ seen, rel seen target ∧ leaf ∈ Leaves seen) →
      rel source target

def Candidate {Vertex : Type*} [DecidableEq Vertex] (edges : Vertex → Vertex → Prop)
    (rel : Symbol Vertex → Symbol Vertex → Prop) : Prop :=
  (∀ s, Support edges s → rel s s) ∧ Transitive rel ∧ CrossConsistent edges rel ∧
    ∀ a b, Input edges a b → rel a b

def Plus {Vertex : Type*} [DecidableEq Vertex] (edges : Vertex → Vertex → Prop)
    (p q : Symbol Vertex) : Prop :=
  ∀ rel, Candidate edges rel → rel p q

def Canonical {Vertex : Type*} (edges : Vertex → Vertex → Prop) :
    Symbol Vertex → Symbol Vertex → Prop
  | .singleton a, .singleton b => a = b
  | .singleton none, .anchored j => Incident edges j
  | .singleton (some i), .anchored j => Incident edges i ∧ Incident edges j ∧ Reach edges i j
  | .anchored i, .anchored j => Incident edges i ∧ Incident edges j ∧ Reach edges i j
  | _, _ => False

def Strong {Vertex : Type*} [DecidableEq Vertex] (arcs : Finset (Vertex × Vertex)) : Prop :=
  ∀ a b, Reach (fun u v => (u, v) ∈ arcs) a b

def Hamiltonian {Vertex : Type*} [DecidableEq Vertex] (arcs : Finset (Vertex × Vertex)) : Prop :=
  ∃ permutation : Equiv.Perm Vertex,
    (∀ u, (u, permutation u) ∈ arcs) ∧
      ∀ a b, Reach (fun u v => permutation u = v) a b

end MinimumClosureDraft
