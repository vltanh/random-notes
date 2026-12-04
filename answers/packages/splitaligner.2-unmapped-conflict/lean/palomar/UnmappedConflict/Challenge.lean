import UnmappedConflict.Model

namespace UnmappedConflictDraft

open Finset
open scoped BigOperators

theorem unmapped_absent_balance {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) :
    ((gene \ projected).card : ℤ) - (projected \ gene).card =
      (gene.card : ℤ) - projected.card := by
  sorry

theorem alternate_quartet_witness {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) (quartet : Pairing Taxon)
    (alt : ¬ Displays projected quartet) :
    Displays gene quartet ↔ Displays (gene \ projected) quartet := by
  sorry

theorem alternate_profile_preserved {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) (quartets : List (Pairing Taxon))
    (alt : ∀ q ∈ quartets, ¬ Displays projected q) :
    supportCount quartets gene = supportCount quartets (gene \ projected) := by
  sorry

theorem split_recovered_from_ledger {Taxon : Type*} [DecidableEq Taxon]
    (gene projected : Finset (Finset Taxon)) :
    (projected \ (projected \ gene)) ∪ (gene \ projected) = gene := by
  sorry

theorem whole_split_witnesses_all_quartets {Taxon : Type*} [DecidableEq Taxon]
    (gene : Finset (Finset Taxon)) (side A B C D : Finset Taxon)
    (edge : side ∈ gene) (supports : side = A ∪ C)
    (separateB : Disjoint side B) (separateD : Disjoint side D) :
    ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, Displays gene ⟨a, c, b, d⟩ := by
  sorry

theorem path_unions_disjoint {Vertex : Type*} [DecidableEq Vertex]
    {m n : ℕ} (one : Fin m → Finset Vertex) (two : Fin n → Finset Vertex)
    (hLocal : ∀ i j, Disjoint (one i) (two j)) :
    Disjoint (univ.biUnion one) (univ.biUnion two) := by
  sorry

theorem pooled_margins_match :
    (∀ side, splitFrequency ensembleI side = splitFrequency ensembleII side) ∧
      ensembleI.map (fun gene => gene ∩ reference) =
        ensembleII.map (fun gene => gene ∩ reference) := by
  sorry

theorem pooled_quartet_profiles_differ :
    branchProfile ensembleI = (1, 2, 3) ∧
      branchProfile ensembleII = (1, 3, 2) := by
  sorry

theorem two_locus_profiles_from_occurrence {Topology : Type*} [DecidableEq Topology]
    (first second : List Topology) (sameLength : first.length = second.length)
    (small : first.length ≤ 2)
    (sameSupport : ∀ topology, topology ∈ first ↔ topology ∈ second) :
    ∀ topology, first.count topology = second.count topology := by
  sorry

end UnmappedConflictDraft
