import Mathlib

namespace SparseTriples

abbrev Digraph (k : ℕ) := Fin k → Fin k → Prop

def EdgeList {k : ℕ} (p : List (Fin k)) : List (Fin k × Fin k) :=
  p.zip (p.drop 1)

def DirectedPath {k : ℕ} (E : Digraph k) (start finish : Fin k) (p : List (Fin k)) : Prop :=
  p.head? = some start ∧ p.getLast? = some finish ∧ p.Nodup ∧
  ∀ (u v : Fin k), (u, v) ∈ EdgeList p → E u v

def IntersectOnly {k : ℕ} (p q allowed : List (Fin k)) : Prop :=
  ∀ v ∈ p, v ∈ q → v ∈ allowed

/-- The four paths in a subdivision of a rooted triple, meeting only at named forks. -/
def Embeds {k : ℕ} (E : Digraph k) (a b c : Fin k) : Prop :=
  ∃ (split pair : Fin k) (s t x y : List (Fin k)),
    split ≠ pair ∧ split ≠ c ∧ pair ≠ a ∧ pair ≠ b ∧
    DirectedPath E split pair s ∧ DirectedPath E split c t ∧
    DirectedPath E pair a x ∧ DirectedPath E pair b y ∧
    IntersectOnly s t [split] ∧ IntersectOnly s x [pair] ∧
    IntersectOnly s y [pair] ∧ IntersectOnly t x [] ∧
    IntersectOnly t y [] ∧ IntersectOnly x y [pair]

/-- Three root-to-leaf routes with a common prefix and no reconvergence. -/
def RouteWitness {k : ℕ} (E : Digraph k) (root a b c : Fin k) : Prop :=
  ∃ (x y z : List (Fin k)),
    DirectedPath E root a x ∧ DirectedPath E root b y ∧ DirectedPath E root c z ∧
    (∀ (u v w : Fin k), (u, w) ∈ EdgeList x ++ EdgeList y ++ EdgeList z →
      (v, w) ∈ EdgeList x ++ EdgeList y ++ EdgeList z → u = v) ∧
    ∃ w ∈ x, w ∈ y ∧ w ∉ z

def Fits {T : Type} (P M support : Set T) : Prop :=
  P ⊆ support ∧ Disjoint M support

end SparseTriples
