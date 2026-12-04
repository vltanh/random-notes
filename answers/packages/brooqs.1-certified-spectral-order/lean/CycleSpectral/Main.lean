module

public import CycleSpectral.Defs

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace CycleSpectral

/-- Every quartet supplies a unit mass to each participating row. -/
theorem constant_rows {d : ℕ} (p : Parameters d) (i : Fin d) :
    ∑ j, populationF p i j = ((d-1).choose 3 : ℝ) := by
  sorry

/-- The square embedding in Theorem 1. -/
theorem four_recovery (p : Parameters 4) (hp : Positive p) :
    ∃ (plane : TwoPlane (populationF p)) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) (Equiv.refl _) ∧
      ∀ i, plane.u i ^ 2 + plane.v i ^ 2 = 1/2 ∧
        plane.u i * plane.u (rotateIndex i 1) + plane.v i * plane.v (rotateIndex i 1) = 0 := by
  sorry

/-- Theorem 2. Perturbation of this strict order is covered by stable_order. -/
theorem reflected_five_recovery (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    Recovers (populationF (reflectedFive a b)) (Equiv.refl _) := by
  sorry

/-- Centered perturbation part of Proposition 3. -/
theorem stable_order {d : ℕ} (hd : 4 ≤ d) (F G : Matrix (Fin d) (Fin d) ℝ)
    (hF : SymmetricConstant F) (hG : SymmetricConstant G)
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d))
    (δ η e : ℝ) (hδ : 0 < δ) (hη : 0 < η) (he : 0 ≤ e)
    (hsep : Separated plane δ) (hgap : HasMargin (points plane) order η)
    (herror : CenteredError F G e) (hbound : e < δ*η/(4+η)) :
    Recovers G order := by
  sorry

/-- The finite gene bound, expressed using independent bounded matrix measurements. -/
theorem sample_order_bound {d m : ℕ} (hd : 4 ≤ d) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : SymmetricConstant F)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d)) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsep : Separated plane δ)
    (hgap : HasMargin (points plane) order η) :
    (μ {ω | ¬Recovers (fun i j => (∑ k, X k ω i j) / (m : ℝ)) order}).toReal ≤
      HoeffdingBound d m δ η := by
  sorry

theorem boundary_nineteen :
    ∃ (plane : TwoPlane (populationF (boundaryPattern 19))) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) (Equiv.refl _) ∧
      180/1000000000 < wedge (points plane 17) (points plane 18) ∧
      wedge (points plane 17) (points plane 18) < 181/1000000000 := by
  sorry

theorem boundary_twenty :
    ∃ (plane : TwoPlane (populationF (boundaryPattern 20))) (δ : ℝ),
      0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) movedTwenty ∧
      ¬ AngularOrder (points plane) (Equiv.refl _) ∧
      -540/10000000000 < wedge (points plane 18) (points plane 19) ∧
      wedge (points plane 18) (points plane 19) < -539/10000000000 := by
  sorry

theorem binary_replay_population :
    Recovers (populationF binaryReplay) (Equiv.refl _) := by
  sorry

end CycleSpectral
