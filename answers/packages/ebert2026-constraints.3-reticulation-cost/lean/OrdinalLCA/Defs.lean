import Mathlib

namespace OrdinalLCA

open scoped BigOperators

def reticulationBound {h : ℕ} (width : Fin h → ℕ) : ℕ :=
  ∑ i, (width i - 1)

def guardBound {h : ℕ} (width : Fin h → ℕ) : ℕ :=
  ∑ i, (width i - 2)

inductive Leaf {h : ℕ} (width : Fin h → ℕ) (g : ℕ)
  | focus
  | marker (layer : Fin h) (slot : Fin (width layer))
  | extra (slot : Fin g)

abbrev Edges (n : ℕ) := Fin n → Fin n → Bool

def Below {n : ℕ} (E : Edges n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => E a b = true) v u

def indegree {n : ℕ} (E : Edges n) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u => E u v = true).card

def outdegree {n : ℕ} (E : Edges n) (u : Fin n) : ℕ :=
  (Finset.univ.filter fun v => E u v = true).card

/-- Root out-degree two, ordinary binary degrees, tree-childness and no shortcuts. -/
def BinaryNormal {n : ℕ} (E : Edges n) (root : Fin n) : Prop :=
  (∀ u v, E u v = true → u < v) ∧
  indegree E root = 0 ∧ outdegree E root = 2 ∧
  (∀ v, v ≠ root →
    (indegree E v = 1 ∧ (outdegree E v = 0 ∨ outdegree E v = 2)) ∨
    (indegree E v = 2 ∧ outdegree E v = 1)) ∧
  (∀ u, outdegree E u > 0 → ∃ v, E u v = true ∧ indegree E v = 1) ∧
  (∀ u v w, v ≠ w → E u v = true → E u w = true → ¬ Below E v w)

def LCA {n : ℕ} (E : Edges n) (a b u : Fin n) : Prop :=
  Below E a u ∧ Below E b u ∧
    ∀ v, Below E a v → Below E b v → Below E u v

def NativeNormal {h : ℕ} (width : Fin h → ℕ) (g : ℕ) : Prop :=
  ∃ (n : ℕ) (root : Fin n) (E : Edges n)
      (label : Leaf width g ↪ Fin n) (u : (i : Fin h) → Fin (width i) → Fin n),
    BinaryNormal E root ∧
    (∀ v, outdegree E v = 0 ↔ ∃ a, label a = v) ∧
    (∀ i j, LCA E (label .focus) (label (.marker i j)) (u i j)) ∧
    (∀ i k (j : Fin (width i)) (l : Fin (width k)), i < k →
      Below E (u k l) (u i j) ∧ u k l ≠ u i j) ∧
    (∀ i (j l : Fin (width i)), j ≠ l → ¬ Below E (label (.marker i j)) (u i l))

end OrdinalLCA
