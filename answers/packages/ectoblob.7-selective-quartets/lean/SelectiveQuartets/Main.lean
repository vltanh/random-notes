import SelectiveQuartets.Defs

open scoped BigOperators
noncomputable section
namespace SelectiveQuartets
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem selection_window (x : Fin 3 → ℕ) (g j k : Fin 3)
    (hgj : g ≠ j) (hgk : g ≠ k) (hjk : j ≠ k) :
    selects x g ↔ x j + priority j g ≤ x g ∧ x k + priority k g ≤ x g := by
  sorry

theorem discrete_conditional_calibration {A : Type*} [Fintype A]
    (ν : A → ℝ) (stat : A → ℝ) (retained : Finset A) (α : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hmass : 0 < ∑ x ∈ retained, ν x) (hα : 0 ≤ α) :
    (∑ x ∈ retained.filter (fun z => fairTail ν stat retained z ≤ α), ν x) ≤
      α * (∑ x ∈ retained, ν x) := by
  sorry

theorem selected_order_monotone (n : ℕ) (w : ℕ → ℝ) (p : ℝ) (t : ℕ)
    (hw : ∀ r, 0 ≤ w r) (hp : 1 / 3 ≤ p) (hmax : p ≤ 1)
    (hbase : 0 < ∑ r ∈ Finset.range (n + 1), orderedMass n r (1 / 3) (w r))
    (hactual : 0 < ∑ r ∈ Finset.range (n + 1), orderedMass n r p (w r)) :
    (∑ r ∈ (Finset.range (n + 1)).filter (fun r => r ≤ t), orderedMass n r p (w r)) /
      (∑ r ∈ Finset.range (n + 1), orderedMass n r p (w r)) ≤
    (∑ r ∈ (Finset.range (n + 1)).filter (fun r => r ≤ t),
        orderedMass n r (1 / 3) (w r)) /
      (∑ r ∈ Finset.range (n + 1), orderedMass n r (1 / 3) (w r)) := by
  sorry

theorem score_slice_iff {d : ℕ} (margin slope : Fin d → ℝ) (seen proposed : ℝ) :
    scoreSlice margin slope seen proposed ↔ scoreBounds margin slope seen proposed := by
  sorry

theorem witness_selection :
    (∑ x ∈ Finset.range 13, ∑ y ∈ (Finset.range (13 - x)).filter (witnessGuide x),
         witnessWeight x y) = 29686272 := by
  sorry

theorem witness_rejection :
    (∑ x ∈ Finset.range 13,
        ∑ y ∈ (Finset.range (13 - x)).filter (fun y =>
          witnessGuide x y ∧ equalityRejectsAtFivePercent x y), witnessWeight x y) = 3784704 := by
  sorry

theorem weighted_simultaneous {J Ω : Type*} [Fintype J] [Fintype Ω]
    (μ : Ω → ℝ) (nulls : Finset J) (p : J → Ω → ℝ) (w : J → ℝ) (α : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hα : 0 ≤ α) (hw : ∀ j, 0 ≤ w j)
    (hwSum : ∑ j ∈ nulls, w j ≤ 1)
    (hp : ∀ j ∈ nulls,
      (∑ x ∈ Finset.univ.filter (fun x => p j x ≤ α * w j), μ x) ≤ α * w j) :
    (∑ x ∈ Finset.univ.filter (fun x => ∃ j ∈ nulls, p j x ≤ α * w j), μ x) ≤ α := by
  sorry

end SelectiveQuartets
