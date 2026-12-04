import TreeThresholds.Model

namespace TreeThresholdsDraft

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

theorem thresholds_equivalent_to_distances (i : Input X) (h : Nat) :
    (∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e) ↔
      ∃ d, Ultrametric d h ∧ SatisfiesDistance i d := by
  sorry

theorem tree_equivalent_to_distances (i : Input X) (h : Nat) :
    (∃ t : RankedTree X, SatisfiesTree i t ∧ t.rank univ ≤ h) ↔
      ∃ d, Ultrametric d h ∧ SatisfiesDistance i d := by
  sorry

theorem nonrecursive_tree_criterion (i : Input X) :
    (∃ t : RankedTree X, SatisfiesTree i t) ↔
      ∃ e, ThresholdLaws e (Fintype.card X - 1) ∧ ThresholdConstraints i e := by
  sorry

theorem least_threshold_model (i : Input X) (h : Nat)
    (feasible : ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e) :
    ∃ e, ThresholdLaws e h ∧ ThresholdConstraints i e ∧
      ∀ f, ThresholdLaws f h → ThresholdConstraints i f →
        ∀ t x y, e t x y → f t x y := by
  sorry

theorem greatest_bounded_ultrametric (i : Input X) (h : Nat)
    (feasible : ∃ d, Ultrametric d h ∧ SatisfiesDistance i d) :
    ∃ d, Greatest i h d := by
  sorry

theorem minimum_height_from_greatest (i : Input X) (h m : Nat)
    (d : X → X → Nat) (hg : Greatest i h d)
    (lower : ∀ x y, x ≠ y → m ≤ d x y)
    (attained : ∃ x y, x ≠ y ∧ d x y = m) :
    Greatest i (h + 1 - m) (fun x y => d x y - (m - 1)) ∧
      ∀ t : RankedTree X, SatisfiesTree i t → h + 1 - m ≤ t.rank univ := by
  sorry

end TreeThresholdsDraft
