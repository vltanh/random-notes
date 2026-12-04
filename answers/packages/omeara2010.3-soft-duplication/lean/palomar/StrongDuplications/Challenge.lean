module

public import Mathlib

/-! Species vertices are binary addresses in a finite rooted tree.
Gene markers can lie at species leaves or at internal vertices.
The original method counts strong duplications only at internal species vertices. -/

set_option autoImplicit false

@[expose] public section

namespace StrongDuplications

open Classical
noncomputable section

abbrev Address := List Bool
abbrev SpeciesTree := Finset Address

def childrenPresent (S : SpeciesTree) (a : Address) : Prop :=
  a ++ [false] ∈ S ∧ a ++ [true] ∈ S

def terminal (S : SpeciesTree) (a : Address) : Prop :=
  a ++ [false] ∉ S ∧ a ++ [true] ∉ S

def ValidSpecies (S : SpeciesTree) : Prop :=
  [] ∈ S ∧ (∀ a ∈ S, a ≠ [] → a.dropLast ∈ S) ∧
  (∀ a ∈ S, childrenPresent S a ∨ terminal S a)

def lca : Address → Address → Address
  | a :: rest, b :: tail => if a = b then a :: lca rest tail else []
  | _, _ => []

def lcaAll : List Address → Address
  | [] => []
  | a :: rest => rest.foldl lca a

inductive BinTree (α : Type) where
  | tip : α → BinTree α
  | join : BinTree α → BinTree α → BinTree α

def leaves {α : Type} : BinTree α → List α
  | .tip a => [a]
  | .join t u => leaves t ++ leaves u

def flatten {α : Type} : BinTree (BinTree α) → BinTree α
  | .tip t => t
  | .join t u => .join (flatten t) (flatten u)

def image : BinTree Address → Address
  | .tip a => a
  | .join t u => lca (image t) (image u)

def isDuplication (a b : Address) : Prop := lca a b = a ∨ lca a b = b

def strong (S : SpeciesTree) : BinTree Address → ℕ
  | .tip _ => 0
  | .join t u => strong S t + strong S u +
    (if isDuplication (image t) (image u) ∧ ¬ terminal S (lca (image t) (image u))
       then 1 else 0)

def brownie : BinTree Address → Bool × ℕ
  | .tip _ => (false, 0)
  | .join t u =>
    let a := brownie t
    let b := brownie u
    let dup := decide (isDuplication (image t) (image u))
    (a.1 || b.1 || !dup, a.2 + b.2 + if dup && (a.1 || b.1) then 1 else 0)

def retainedMultiplicity (S : SpeciesTree) (marks : List Address) (a : Address) : ℕ :=
  if terminal S a then min 1 (marks.count a) else marks.count a

def pathLoad (S : SpeciesTree) (marks : List Address) (a : Address) : ℕ :=
  ∑ x ∈ S.filter (fun x => x <+: a), retainedMultiplicity S marks x

def minLocal (S : SpeciesTree) (marks : List Address) : ℕ :=
  (S.filter (terminal S)).sup (pathLoad S marks) - 1

def maxLocal (S : SpeciesTree) (marks : List Address) : ℕ :=
  if terminal S (lcaAll marks) then 0
  else if lcaAll marks ∈ marks then marks.length - 1 else marks.length - 2

inductive SoftTree where
  | tip : Address → SoftTree
  | fork : List SoftTree → SoftTree

inductive Refines : SoftTree → BinTree Address → Prop
  | tip (a : Address) : Refines (.tip a) (.tip a)
  | fork {children : List SoftTree} {pieces : List (BinTree Address)}
      (hlen : children.length = pieces.length)
      (aligned : ∀ v w, (v, w) ∈ children.zip pieces → Refines v w)
      (top : BinTree (BinTree Address)) (hTop : (leaves top).Perm pieces) :
      Refines (.fork children) (flatten top)

structure Summary where
  rootImage : Address
  low : ℕ
  high : ℕ

inductive Endpoints (S : SpeciesTree) : SoftTree → Summary → Prop
  | tip (a : Address) (hS : a ∈ S) (hTerminal : terminal S a) :
      Endpoints S (.tip a) ⟨a, 0, 0⟩
  | fork {children : List SoftTree} {parts : List Summary} (hArity : 2 ≤ children.length)
      (hlen : parts.length = children.length)
      (aligned : ∀ v z, (v, z) ∈ children.zip parts → Endpoints S v z) :
      Endpoints S (.fork children)
        ⟨lcaAll (parts.map Summary.rootImage),
          minLocal S (parts.map Summary.rootImage) + (parts.map Summary.low).sum,
          maxLocal S (parts.map Summary.rootImage) + (parts.map Summary.high).sum⟩

end
end StrongDuplications

namespace StrongDuplicationsChallenge

open StrongDuplications

/-- Brownie's inherited marked bit identifies exactly those clades mapped internally. -/
theorem brownie_equivalence (S : SpeciesTree) (hS : ValidSpecies S)
    (t : BinTree Address) (hLeaves : ∀ a ∈ leaves t, a ∈ S ∧ terminal S a) :
    ((brownie t).1 = true ↔ ¬ terminal S (image t)) ∧
    (brownie t).2 = strong S t := by
  sorry

/-- The local score spectrum is given by the retained-path lower endpoint and the closed upper endpoint. -/
theorem local_spectrum (S : SpeciesTree) (hS : ValidSpecies S)
    (marks : List Address) (hMarks : ∀ a ∈ marks, a ∈ S) (hArity : 2 ≤ marks.length)
    (k : ℕ) :
    (∃ t : BinTree Address, (leaves t).Perm marks ∧ strong S t = k) ↔
      minLocal S marks ≤ k ∧ k ≤ maxLocal S marks := by
  sorry

/-- Local intervals glue independently at the original gene vertices. -/
theorem locus_spectrum (S : SpeciesTree) (hS : ValidSpecies S)
    (g : SoftTree) (summary : Summary) (hSummary : Endpoints S g summary) (k : ℕ) :
    (∃ t, Refines g t ∧ image t = summary.rootImage ∧ strong S t = k) ↔
      summary.low ≤ k ∧ k ≤ summary.high := by
  sorry

end StrongDuplicationsChallenge
