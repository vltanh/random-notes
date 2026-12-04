import Mathlib

namespace NetworkLedgerDraft

open Finset
open scoped BigOperators

/-- A nontrivial cut of the coverage, represented here by either side. -/
def Nontrivial {Taxon : Type*} [DecidableEq Taxon]
    (coverage side : Finset Taxon) : Prop :=
  side ⊆ coverage ∧ 2 ≤ side.card ∧ 2 ≤ (coverage \ side).card

/-- Whether an entire attachment part is contained on one side of the cut. -/
def DoesNotCut {Taxon : Type*} [DecidableEq Taxon]
    (coverage side part : Finset Taxon) : Prop :=
  part ⊆ side ∨ part ⊆ coverage \ side

def totalOccupancy {Blob : Type*} [Fintype Blob]
    {State : Blob → Type*} (fixed : ℕ)
    (localCount : (b : Blob) → State b → ℕ) (state : (b : Blob) → State b) : ℕ :=
  fixed + ∑ b, localCount b (state b)

def optionalVocabulary {Blob Split : Type*} [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (localSplits : (b : Blob) → State b → Finset Split) (b : Blob) : Finset Split :=
  univ.biUnion (localSplits b)

def displayed {Blob Split : Type*} [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} (fixed : Finset Split)
    (localSplits : (b : Blob) → State b → Finset Split)
    (state : (b : Blob) → State b) : Finset Split :=
  fixed ∪ univ.biUnion (fun b => localSplits b (state b))

def rf {Split : Type*} [DecidableEq Split] (display gene : Finset Split) : ℤ :=
  (display \ gene).card + ((gene \ display).card : ℤ)

def signedScore {Split : Type*} [DecidableEq Split] (gene splits : Finset Split) : ℤ :=
  ∑ s ∈ splits, if s ∈ gene then (-1 : ℤ) else 1

def productLaw {Blob : Type*} [Fintype Blob]
    {State : Blob → Type*} (weight : (b : Blob) → State b → ℚ)
    (state : (b : Blob) → State b) : ℚ :=
  ∏ b, weight b (state b)

def occupancyPgf {State : Type*} [Fintype State]
    (count : State → ℕ) (weight : State → ℚ) (z : ℚ) : ℚ :=
  ∑ state, weight state * z ^ count state

end NetworkLedgerDraft
