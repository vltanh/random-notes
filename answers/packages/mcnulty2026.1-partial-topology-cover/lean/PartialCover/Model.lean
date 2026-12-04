import Mathlib

namespace PartialCoverDraft

open Finset
open scoped BigOperators

noncomputable def mass {S : Type*} [Fintype S] (weight : S → ℝ) (event : S → Prop) : ℝ := by
  classical
  exact ∑ x, if event x then weight x else 0

def locusProductWeight {Coordinate : Type*} [Fintype Coordinate]
    {Cell : Coordinate → Type*}
    (weight : (i : Coordinate) → Cell i → ℝ)
    (state : (i : Coordinate) → Cell i) : ℝ :=
  ∏ i, weight i (state i)

def covered {Split State : Type*} [DecidableEq Split]
    (observed : Split → State → Prop) (block : Finset Split) (state : State) : Prop :=
  ∀ s ∈ block, observed s state

def allMissed {Split State : Type*} [DecidableEq Split]
    (observed : Split → State → Prop) (miss : Finset Split) (state : State) : Prop :=
  ∀ s ∈ miss, ¬ observed s state

def greaterCount (left right : ℕ → ℝ) : Prop :=
  ∀ r, (∑ a ∈ range (r + 1), left a) ≤ ∑ a ∈ range (r + 1), right a

def normalizedMass (d : ℕ → ℝ) (size : ℕ) : Prop :=
  (∀ n, 0 ≤ d n) ∧ (∀ n, size < n → d n = 0) ∧
    (∑ n ∈ range (size + 1), d n) = 1

def convolution (left right : ℕ → ℝ) (count : ℕ) : ℝ :=
  ∑ n ∈ range (count + 1), left n * right (count - n)

def passEdge (d : ℕ → ℝ) (kernel : ℕ → ℕ → ℝ) (size state : ℕ) : ℝ :=
  ∑ n ∈ range (size + 1), d n * kernel n state

def completionFactor (loci : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ loci

def rootFactor (loci : ℕ) (pLeft pRight : ℝ) : ℝ :=
  1 - ((1 - pLeft) * (1 - pRight)) ^ loci

structure Profile where
  count : ℕ → ℝ
  bound : ℝ

def Adverse (first second : Profile) : Prop :=
  greaterCount first.count second.count ∧ first.bound ≤ second.bound

end PartialCoverDraft
