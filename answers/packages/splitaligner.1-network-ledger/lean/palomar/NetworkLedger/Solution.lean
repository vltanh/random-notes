import NetworkLedger.Model

namespace NetworkLedgerDraft

open Finset
open scoped BigOperators

theorem cross_blob_cut_is_bridge {Taxon : Type*} [DecidableEq Taxon]
    (coverage side left right : Finset Taxon)
    (partition : left ∪ right = coverage) (separate : Disjoint left right)
    (nontrivial : Nontrivial coverage side)
    (leftUncut : DoesNotCut coverage side left) (rightUncut : DoesNotCut coverage side right) :
    side = left ∨ side = right := by
  sorry

theorem optional_vocabularies_disjoint {Blob Split : Type*} [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (fixed : Finset Split) (localSplits : (b : Blob) → State b → Finset Split)
    (outside : ∀ b state, Disjoint fixed (localSplits b state))
    (bridge : ∀ b c (sb : State b) (sc : State c), b ≠ c →
      ∀ s ∈ localSplits b sb, s ∈ localSplits c sc → s ∈ fixed) :
    Pairwise (fun b c => Disjoint (optionalVocabulary localSplits b)
      (optionalVocabulary localSplits c)) := by
  sorry

theorem occupancy_zero {Blob : Type*} [Fintype Blob]
    {State : Blob → Type*} (fixed : ℕ) (localCount : (b : Blob) → State b → ℕ)
    (state : (b : Blob) → State b) :
    totalOccupancy fixed localCount state = 0 ↔
      fixed = 0 ∧ ∀ b, localCount b (state b) = 0 := by
  sorry

theorem unique_iff_other_blobs_absent {Blob : Type*} [Fintype Blob] [DecidableEq Blob]
    {State : Blob → Type*} (fixed : ℕ) (localCount : (b : Blob) → State b → ℕ)
    (state : (b : Blob) → State b) (owner : Blob)
    (witness : 0 < localCount owner (state owner)) :
    totalOccupancy fixed localCount state = 1 ↔
      fixed + localCount owner (state owner) = 1 ∧
        ∀ b, b ≠ owner → localCount b (state b) = 0 := by
  sorry

theorem occupancy_pgf_product {Blob : Type*} [Fintype Blob] [DecidableEq Blob]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (fixed : ℕ) (localCount : (b : Blob) → State b → ℕ)
    (weight : (b : Blob) → State b → ℚ) (z : ℚ) :
    occupancyPgf (totalOccupancy fixed localCount) (productLaw weight) z =
      z ^ fixed * ∏ b, occupancyPgf (localCount b) (weight b) z := by
  sorry

theorem rf_local_sum {Blob Split : Type*} [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} (gene fixed : Finset Split)
    (localSplits : (b : Blob) → State b → Finset Split)
    (state : (b : Blob) → State b)
    (outside : ∀ b, Disjoint fixed (localSplits b (state b)))
    (distinct : Pairwise (fun b c => Disjoint (localSplits b (state b))
      (localSplits c (state c)))) :
    rf (displayed fixed localSplits state) gene =
      (gene.card : ℤ) + signedScore gene fixed + ∑ b, signedScore gene (localSplits b (state b)) := by
  sorry

theorem exact_display_iff_local_matches {Blob Split : Type*}
    [Fintype Blob] [DecidableEq Split]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (gene fixed : Finset Split) (localSplits : (b : Blob) → State b → Finset Split)
    (state : (b : Blob) → State b)
    (outside : ∀ b, Disjoint fixed (optionalVocabulary localSplits b))
    (distinct : Pairwise (fun b c => Disjoint (optionalVocabulary localSplits b)
      (optionalVocabulary localSplits c)))
    (hf : fixed ⊆ gene) (vs : gene ⊆ fixed ∪ univ.biUnion (optionalVocabulary localSplits)) :
    displayed fixed localSplits state = gene ↔
      ∀ b, localSplits b (state b) = gene ∩ optionalVocabulary localSplits b := by
  sorry

theorem product_probability_local_matches {Blob : Type*} [Fintype Blob] [DecidableEq Blob]
    {State : Blob → Type*} [∀ b, Fintype (State b)]
    (allowed : (b : Blob) → Finset (State b)) (weight : (b : Blob) → State b → ℚ) :
    (∑ state ∈ univ.pi allowed, ∏ b : Blob, weight b (state b (mem_univ b))) =
      ∏ b, ∑ s ∈ allowed b, weight b s := by
  sorry

theorem two_gall_multiplicity (z : ℚ) :
    (1 / 4 : ℚ) * (z ^ 2 + z ^ 3 + z ^ 3 + z ^ 4) =
      z ^ 2 * ((1 + z) / 2) ^ 2 := by
  sorry

end NetworkLedgerDraft
