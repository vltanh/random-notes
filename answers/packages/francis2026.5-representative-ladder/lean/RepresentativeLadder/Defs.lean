import Mathlib

namespace RepresentativeLadder

inductive Slot
  | rootRight
  | cross (stage : ℕ)
  | rightEdge (stage : ℕ)
  | finalLeft
  deriving DecidableEq, Repr

inductive Node
  | root
  | left (stage : ℕ)
  | right (stage : ℕ)
  | chain (slot : Slot) (position : ℕ)
  | leaf (slot : Slot) (position : ℕ)
  | finish
  deriving DecidableEq, Repr

/-- Ordered endpoints of each of the four slot types. -/
def endpoints (s : ℕ) : Slot → Node × Node
  | .rootRight => (.root, .right 0)
  | .cross i => (.left i, .right i)
  | .rightEdge i => (.right i, .right (i + 1))
  | .finalLeft => (.left (2 * s - 1), .right (2 * s))

def enabled (s : ℕ) : Slot → Prop
  | .rootRight | .finalLeft => True
  | .cross i | .rightEdge i => i < 2 * s

/-- A one-leaf guard on the root arm, each early right arc and the final cross arc. -/
def sideSize (s : ℕ) (early late : Fin s → ℕ) : Slot → ℕ
  | .rootRight | .finalLeft => 1
  | .cross i => if h : i < s then early ⟨i, h⟩ else 0
  | .rightEdge i => if i < s then 1 else
      if h : i - s < s then late ⟨i - s, h⟩ else 0

def ladderArc (s : ℕ) (early late : Fin s → ℕ) (x y : Node) : Prop :=
  (x = .root ∧ y = .left 0) ∨
  (∃ i, i + 1 < 2 * s ∧ x = .left i ∧ y = .left (i + 1)) ∨
  (x = .right (2 * s) ∧ y = .finish) ∨
  ∃ t : Slot, enabled s t ∧
    let k := sideSize s early late t
    let (a, b) := endpoints s t
    (k = 0 ∧ x = a ∧ y = b) ∨
    (0 < k ∧ x = a ∧ y = .chain t 0) ∨
    (∃ i, i + 1 < k ∧ x = .chain t i ∧ y = .chain t (i + 1)) ∨
    (0 < k ∧ x = .chain t (k - 1) ∧ y = b) ∨
    (∃ i, i < k ∧ x = .chain t i ∧ y = .leaf t i)

def rightParent : Node → Bool
  | .root | .right _ | .chain .rootRight _ | .chain (.rightEdge _) _ => true
  | _ => false

def switchedArc (s : ℕ) (early late : Fin s → ℕ) (choose : ℕ → Bool)
    (x y : Node) : Prop :=
  ladderArc s early late x y ∧
    match y with
    | .right i => rightParent x = choose i
    | _ => True

def RootPath (G : Node → Node → Prop) (target : Node) (path : List Node) : Prop :=
  path.head? = some .root ∧ path.getLast? = some target ∧ path.Nodup ∧
    ∀ (u v : Node), (u, v) ∈ path.zip (path.drop 1) → G u v

def Displays (s : ℕ) (early late : Fin s → ℕ) (a b c : Node) : Prop :=
  ∃ (choose : ℕ → Bool) (p q r : List Node),
    RootPath (switchedArc s early late choose) a p ∧
    RootPath (switchedArc s early late choose) b q ∧
    RootPath (switchedArc s early late choose) c r ∧
    ∃ v ∈ p, v ∈ q ∧ v ∉ r

def earlyLeaf {s : ℕ} (slot : Fin s) (place : ℕ) : Node :=
  .leaf (.cross slot.val) place

def lateLeaf {s : ℕ} (slot : Fin s) (place : ℕ) : Node :=
  .leaf (.rightEdge (s + slot.val)) place

def AllThree {s : ℕ} (early late : Fin s → ℕ) (a b c : Node) : Prop :=
  Displays s early late a b c ∧ Displays s early late a c b ∧ Displays s early late b c a

structure WeightedTriple (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  distinct : a ≠ b ∧ a ≠ c ∧ b ≠ c
  weight : ℕ

def totalWeight {n : ℕ} (rows : List (WeightedTriple n)) : ℕ :=
  (rows.map WeightedTriple.weight).sum

def coveredWeight {n : ℕ} (cert : Fin n → Fin n → Fin n → Bool)
    (rows : List (WeightedTriple n)) (label : Equiv.Perm (Fin n)) : ℕ :=
  (rows.map fun t => if cert (label t.a) (label t.b) (label t.c) then t.weight else 0).sum

def orderedCount {n : ℕ} (cert : Fin n → Fin n → Fin n → Bool) : ℕ :=
  (((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ cert t.1 t.2.1 t.2.2 = true)).card

end RepresentativeLadder
