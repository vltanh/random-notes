import Mathlib

namespace UnmappedConflictDraft

open Finset
open scoped BigOperators

/-- The two sides of a quartet resolution, considered as paired leaves. -/
structure Pairing (Taxon : Type*) where
  a : Taxon
  b : Taxon
  c : Taxon
  d : Taxon

/-- A split side witnesses a resolved pairing in one of its orientations. -/
def Witness {Taxon : Type*} [DecidableEq Taxon]
    (side : Finset Taxon) (pair : Pairing Taxon) : Prop :=
  (pair.a ∈ side ∧ pair.b ∈ side ∧ pair.c ∉ side ∧ pair.d ∉ side) ∨
  (pair.a ∉ side ∧ pair.b ∉ side ∧ pair.c ∈ side ∧ pair.d ∈ side)

def Displays {Taxon : Type*} [DecidableEq Taxon]
    (edges : Finset (Finset Taxon)) (pair : Pairing Taxon) : Prop :=
  ∃ side ∈ edges, Witness side pair

noncomputable def supportCount {Taxon : Type*} [DecidableEq Taxon]
    (quartets : List (Pairing Taxon)) (edges : Finset (Finset Taxon)) : ℕ := by
  classical
  exact (quartets.filter fun q => decide (Displays edges q)).length

abbrev FiveTaxa := Fin 5
abbrev Gene := Finset (Finset FiveTaxa)

def reference : Gene := {{0, 1}, {3, 4}}

def ensembleI : List Gene :=
  [{{0, 1}, {2, 3}}, {{0, 2}, {1, 4}}, {{1, 3}, {2, 4}}]

def ensembleII : List Gene :=
  [{{0, 1}, {2, 4}}, {{0, 2}, {1, 3}}, {{1, 4}, {2, 3}}]

def splitFrequency (ensemble : List Gene) (side : Finset FiveTaxa) : ℕ :=
  (ensemble.filter fun gene => decide (side ∈ gene)).length

/-- The tested reference edge has blocks (01), 2, 3 and 4. -/
noncomputable def branchProfile (ensemble : List Gene) : ℕ × ℕ × ℕ :=
  ((ensemble.map (supportCount [⟨0, 2, 3, 4⟩, ⟨1, 2, 3, 4⟩])).sum,
   (ensemble.map (supportCount [⟨0, 3, 2, 4⟩, ⟨1, 3, 2, 4⟩])).sum,
   (ensemble.map (supportCount [⟨0, 4, 2, 3⟩, ⟨1, 4, 2, 3⟩])).sum)

end UnmappedConflictDraft
