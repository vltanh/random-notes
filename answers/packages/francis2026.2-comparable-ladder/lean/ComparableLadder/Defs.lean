import Mathlib

namespace ComparableLadder

/-- Slots are named by their structural positions in the left core.
For the mirror, use the relabelled arc at the same position. -/
inductive Slot
  | stem | rootP | rootQ | pA | pV | qV | qT | vS | tD | tU | sB | sU | uC
  deriving DecidableEq, Repr

def slots : List Slot :=
  [.stem, .rootP, .rootQ, .pA, .pV, .qV, .qT, .vS, .tD, .tU, .sB, .sU, .uC]

/-- The seven allowable slot matches, in internal-position coordinates. -/
def matchSlot : Slot → Option Slot
  | .stem => some .stem
  | .rootP => some .rootQ
  | .rootQ => some .rootP
  | .pA => some .tD
  | .tD => some .pA
  | .sB => some .uC
  | .uC => some .sB
  | _ => none

inductive Tree
  | leaf (label : ℕ)
  | fork (left right : Tree)
  deriving DecidableEq, Repr

inductive Tree.Iso : Tree → Tree → Prop
  | leaf (ℓ : ℕ) : Iso (.leaf ℓ) (.leaf ℓ)
  | fork {l r l' r' : Tree} : Iso l l' → Iso r r' → Iso (.fork l r) (.fork l' r')
  | swap {l r l' r' : Tree} : Iso l r' → Iso r l' → Iso (.fork l r) (.fork l' r')

def Tree.leaves : Tree → List ℕ
  | .leaf label => [label]
  | .fork l r => l.leaves ++ r.leaves

def Tree.displays (a b c : ℕ) : Tree → Prop
  | .leaf _ => False
  | .fork l r =>
      (a ∈ l.leaves ∧ b ∈ l.leaves ∧ c ∈ r.leaves) ∨
      (a ∈ r.leaves ∧ b ∈ r.leaves ∧ c ∈ l.leaves) ∨
      l.displays a b c ∨ r.displays a b c

abbrev Extension := Slot → List Tree

def extraLabels (f : Extension) : List ℕ :=
  slots.flatMap fun slot => (f slot).flatMap Tree.leaves

def Valid (f : Extension) : Prop :=
  (extraLabels f).Nodup ∧ ∀ ℓ ∈ extraLabels f, 4 ≤ ℓ

def emptyExtension : Extension := fun _ => []

def singletonExtension (slot : Slot) (ℓ : ℕ) : Extension :=
  fun s => if s = slot then [.leaf ℓ] else []

def join : Option Tree → Option Tree → Option Tree
  | some l, some r => some (.fork l r)
  | some t, none | none, some t => some t
  | none, none => none

/-- A switched-off continuation still keeps the pendant grafts on the path. -/
def decorate (f : Extension) (slot : Slot) (below : Option Tree) : Option Tree :=
  (f slot).foldr (fun side continuation => join (some side) continuation) below

/-- Old labels A, B, C, D are 0, 1, 2, 3. The mirror applies (A D)(B C).
The two independent switches select the parents of v and u. -/
def switchTree (mirror : Bool) (f : Extension) (fromP fromS : Bool) : Option Tree :=
  let old (i : ℕ) := some (Tree.leaf (if mirror then 3 - i else i))
  let u := decorate f .uC (old 2)
  let s := join (decorate f .sB (old 1)) (decorate f .sU (if fromS then u else none))
  let v := decorate f .vS s
  let t := join (decorate f .tD (old 3)) (decorate f .tU (if fromS then none else u))
  let p := join (decorate f .pA (old 0)) (decorate f .pV (if fromP then v else none))
  let q := join (decorate f .qT t) (decorate f .qV (if fromP then none else v))
  decorate f .stem (join (decorate f .rootP p) (decorate f .rootQ q))

def R (mirror : Bool) (f : Extension) : Set (ℕ × ℕ × ℕ) :=
  fun row =>
    let a := row.1
    let b := row.2.1
    let c := row.2.2
    a < b ∧ c ≠ a ∧ c ≠ b ∧
      ∃ chooseV chooseU : Bool, ∃ tree : Tree,
        switchTree mirror f chooseV chooseU = some tree ∧ tree.displays a b c

def Matches (f g : Extension) : Prop :=
  ∀ s : Slot, match matchSlot s with
    | some t => List.Forall₂ Tree.Iso (f s) (g t)
    | none => f s = [] ∧ g s = []

end ComparableLadder
