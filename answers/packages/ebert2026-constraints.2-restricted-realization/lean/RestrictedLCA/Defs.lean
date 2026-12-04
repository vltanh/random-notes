import Mathlib

namespace RestrictedLCA

inductive Kind
  | requireStrict | requireEqual | forbidStrict | forbidWeak

inductive Position
  | lower | equal | higher | incomparable

def pairBlock {X B : Type} [DecidableEq B] (part : X → B) (p : X × X) : Option B :=
  if part p.1 = part p.2 then some (part p.1) else none

/-- None means the comparison is passed into a single recursive child. -/
def atRoot {X B : Type} [DecidableEq B] (part : X → B)
    (p q : X × X) : Option Position :=
  match pairBlock part p, pairBlock part q with
  | none, none => some .equal
  | some _, none => some .lower
  | none, some _ => some .higher
  | some a, some b => if a = b then none else some .incomparable

def rootOK (kind : Kind) : Option Position → Prop
  | none => True
  | some .lower => match kind with
    | .requireStrict => True
    | _ => False
  | some .equal => match kind with
    | .requireEqual | .forbidStrict => True
    | _ => False
  | some .higher | some .incomparable => match kind with
    | .forbidStrict | .forbidWeak => True
    | _ => False

def closedUnderRule {X B : Type} (part : X → B) (p q : X × X) : Kind → Prop
  | .requireStrict =>
      part p.1 = part p.2 ∧ (part q.1 = part q.2 → part p.1 = part q.1)
  | .requireEqual =>
      (part p.1 = part p.2 ∨ part q.1 = part q.2) →
        part p.1 = part p.2 ∧ part p.1 = part q.1 ∧ part q.1 = part q.2
  | .forbidStrict => part p.1 = part p.2 → part q.1 = part q.2
  | .forbidWeak => part q.1 = part q.2

def boolEquality (a b c d : Bool) : Prop :=
  (a ≠ b ∧ c ≠ d) ∨ (a = b ∧ b = c ∧ c = d)

def bit (b : Bool) : ℕ := if b then 1 else 0

abbrev Clause := ℕ × ℕ × ℕ

def clauseSum (value : ℕ → Bool) (c : Clause) : ℕ :=
  bit (value c.1) + bit (value c.2.1) + bit (value c.2.2)

def SelectorModel (C : List Clause) (d : Bool) (value : ℕ → Bool) : Prop :=
  ∀ c ∈ C, clauseSum value c + bit d = 1

end RestrictedLCA
