import StarStickiness.Model

namespace StarStickinessDraft

open scoped BigOperators
open MeasureTheory Finset

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

theorem completing_pairs_reduces_slope
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (w : Finset (LeafPair X)) :
    SampleSlope weight data (ConnectedCompletion w) ≤ SampleSlope weight data w := by
  sorry

theorem rooted_star_cut_criterion
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      ∀ w, PartitionSet w → 0 ≤ SampleSlope weight data w := by
  sorry

theorem optimal_star_iff_balanced_allocation
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i)) :
    (∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u) ↔
      PositiveAllocation weight data := by
  sorry

theorem nonunique_star_iff_closed_partition
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (hnonstar : ∀ i, 0 < weight i → 0 < Radius (data i)) :
    (∃ u, Ultra u ∧ 0 < Radius u ∧ SampleLoss weight data u = SampleLoss weight data 0) ↔
      ∃ w, PartitionSet w ∧ w.Nonempty ∧ w ≠ univ ∧
        ImplicationsClosed weight data w := by
  sorry

theorem positive_star_atom_implies_uniqueness
    (hn : 3 ≤ Fintype.card X)
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hu : ∀ i, Ultra (data i))
    (hstar : ∀ u, Ultra u → SampleLoss weight data 0 ≤ SampleLoss weight data u)
    (ha : ∃ i, 0 < weight i ∧ Radius (data i) = 0) :
    ∀ u, Ultra u → 0 < Radius u → SampleLoss weight data 0 < SampleLoss weight data u := by
  sorry

theorem exchangeable_ambient_star_margin
    (hn : 3 ≤ Fintype.card X)
    (law : Measure (LeafPair X → ℝ)) [IsProbabilityMeasure law]
    (hperm : ∀ p : Equiv.Perm X, Measure.map (relabel p) law = law)
    (hu : ∀ᵐ y ∂law, Ultra y)
    (h2 : Integrable (fun y => Radius y ^ 2) law)
    (hR : 0 < ∫ y, Radius y ∂law) (u : LeafPair X → ℝ) :
    PopulationLoss law 0 +
        (∫ y, Radius y ∂law) * Radius u / ((Fintype.card X).choose 2 : ℝ) ≤
      PopulationLoss law u := by
  sorry


theorem eventual_empirical_star
    (hn : 3 ≤ Fintype.card X) (data : ℕ → LeafPair X → ℝ)
    (hu : ∀ i, Ultra (data i)) (limit : Finset (LeafPair X) → ℝ)
    (hl : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ → 0 < limit w)
    (hc : ∀ w, PartitionSet w → w.Nonempty → w ≠ univ →
      Filter.Tendsto
        (fun m : ℕ => SampleSlope (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) w)
        Filter.atTop (nhds (limit w))) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ u, Ultra u → 0 < Radius u →
        SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) 0 <
        SampleLoss (fun _ : Fin m => (1 : ℝ) / (m : ℝ))
          (fun i : Fin m => data i.val) u := by
  sorry

end StarStickinessDraft
