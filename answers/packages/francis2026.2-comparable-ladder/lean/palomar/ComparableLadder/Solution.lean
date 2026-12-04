import ComparableLadder.Defs

namespace ComparableLadderChallenge
open ComparableLadder

/-- The two four-leaf cores have equal complete rooted-triple sets. -/
theorem core_collision :
    R false emptyExtension = R true emptyExtension := by
  sorry

/-- The one-leaf comparison in Table 1. -/
theorem single_leaf_matching (s t : Slot) (e : ℕ) (he : 4 ≤ e) :
    R false (singletonExtension s e) = R true (singletonExtension t e) ↔
      matchSlot s = some t := by
  sorry

/-- Theorem 1 in the switched-tree model, including arbitrary pendant tree lists. -/
theorem extension_classification (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset) :
    R false f = R true g ↔ Matches f g := by
  sorry

/-- Corollary 2 for elongation of either arc of the near-stack path. -/
theorem elongation_separates (f g : Extension) (hf : Valid f) (hg : Valid g)
    (sameLabels : (extraLabels f).toFinset = (extraLabels g).toFinset)
    (stretch : f .vS ≠ [] ∨ f .sU ≠ []) :
    R false f ≠ R true g := by
  sorry

end ComparableLadderChallenge
