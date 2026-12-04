module

public import StrongDuplications.Defs

set_option autoImplicit false

@[expose] public section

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
