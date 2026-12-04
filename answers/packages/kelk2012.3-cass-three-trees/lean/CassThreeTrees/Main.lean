import CassThreeTrees.Defs

namespace CassThreeTrees

theorem three_binary_inputs :
    firstTree.card = 6 ∧ secondTree.card = 6 ∧ thirdTree.card = 6 ∧
    firstTree ≠ secondTree ∧ secondTree ≠ thirdTree ∧ firstTree ≠ thirdTree ∧
    laminar (atoms ∪ {taxa} ∪ firstTree) ∧
    laminar (atoms ∪ {taxa} ∪ secondTree) ∧
    laminar (atoms ∪ {taxa} ∪ thirdTree) ∧ wanted.card = 16 := by
  sorry

theorem single_tangled_component :
    separating wanted taxa ∧ connectedIncompatibility wanted ∧ unionAtoms wanted = taxa := by
  sorry

theorem leaf_deletion_triple (x : ℕ) (taxon : x ∈ taxa) :
    ∃ a ∈ restrict wanted (taxa.erase x), ∃ b ∈ restrict wanted (taxa.erase x),
      ∃ c ∈ restrict wanted (taxa.erase x),
        ¬compatible a b ∧ ¬compatible a c ∧ ¬compatible b c := by
  sorry

theorem optimal_level_is_three :
    phylogenetic figureNetwork ∧ represents figureNetwork wanted ∧ atMostLevel figureNetwork 3 ∧
    ∀ n, phylogenetic n → represents n wanted → ¬atMostLevel n 2 := by
  sorry

theorem cass_has_no_raw_candidate_through_three {k : ℕ} (bound : k ≤ 3) :
    ¬∃ n, RawCass k wanted atoms n := by
  sorry

theorem cass_can_return_level_four :
    ∃ raw final, RawCass 4 wanted atoms raw ∧ Relation.ReflTransGen TidyStep raw final ∧
      phylogenetic final ∧ represents final wanted ∧ atMostLevel final 4 ∧
      ¬atMostLevel final 3 ∧
      biconnected final (final.vertices.filter fun v => outgoing final v ≠ ∅) := by
  sorry

end CassThreeTrees
