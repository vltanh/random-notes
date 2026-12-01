import FourCycleCalibration.DNADefs

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FourCycleCalibration

/-- Exact strong lumpability, including the parity character. Positivity of
    the resulting fidelity is a separate model assumption in the repair. -/
theorem k3_character_lumping (w : Fin 4 → ℝ)
    (hw : w 0+w 1+w 2+w 3 = 1) (j : Fin 3) (x : DNABase) (b : Bit) :
    (∑ y : DNABase, if dnaProjection j y = b then k3Kernel w x y else 0) =
      cfnKernel (k3Fidelity w j) (dnaProjection j x) b := by
  rcases x with ⟨x₀,x₁⟩
  fin_cases j <;> fin_cases x₀ <;> fin_cases x₁ <;> fin_cases b <;>
    norm_num [dnaProjection, k3Kernel, k3Fidelity, cfnKernel,
      Fintype.sum_prod_type, Fin.sum_univ_succ] <;> linarith

theorem uniform_character_pushforward (j : Fin 3) (b : Bit) :
    (∑ x : DNABase, if dnaProjection j x = b then (1/4 : ℝ) else 0) = 1/2 := by
  fin_cases j <;> fin_cases b <;>
    norm_num [dnaProjection, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem jc_as_k3 (ρ : ℝ) (x y : DNABase) :
    k3Kernel (jcWeights ρ) x y = jcKernel ρ x y := by
  rcases x with ⟨x₀,x₁⟩
  rcases y with ⟨y₀,y₁⟩
  fin_cases x₀ <;> fin_cases x₁ <;> fin_cases y₀ <;> fin_cases y₁ <;>
    norm_num [k3Kernel, jcWeights, jcKernel]

theorem jc_character_fidelity (ρ : ℝ) (j : Fin 3) :
    k3Fidelity (jcWeights ρ) j = ρ := by
  fin_cases j <;> norm_num [k3Fidelity, jcWeights] <;> ring

theorem jc_kernel_composition (ρ σ : ℝ) (x y : DNABase) :
    (∑ z : DNABase, jcKernel ρ x z*jcKernel σ z y) = jcKernel (ρ*σ) x y := by
  rcases x with ⟨x₀,x₁⟩
  rcases y with ⟨y₀,y₁⟩
  fin_cases x₀ <;> fin_cases x₁ <;> fin_cases y₀ <;> fin_cases y₁ <;>
    norm_num [jcKernel, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

theorem jc_kernel_mixture (ρ σ g : ℝ) (x y : DNABase) :
    g*jcKernel ρ x y+(1-g)*jcKernel σ x y =
      jcKernel (g*ρ+(1-g)*σ) x y := by
  by_cases h : x = y <;> simp only [jcKernel, h, if_true, if_false] <;> ring

theorem jc_mismatch_formula (ρ : ℝ) : jcMismatch ρ = 3*(1-ρ)/4 := by
  norm_num [jcMismatch, jcKernel, Fintype.sum_prod_type, Fin.sum_univ_succ] <;> ring

theorem jc_corrected_distance (ρ : ℝ) :
    jcDistance (jcMismatch ρ) = (3/2 : ℝ)*cfnDistance ρ := by
  rw [jc_mismatch_formula]
  have h : 1-(4/3 : ℝ)*(3*(1-ρ)/4) = ρ := by ring
  unfold jcDistance cfnDistance
  rw [h]
  ring

theorem jc_distance_sum_products {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    jcDistance (jcMismatch ρ)+jcDistance (jcMismatch σ) =
      -(3/4 : ℝ)*Real.log (ρ*σ) := by
  rw [jc_corrected_distance, jc_corrected_distance,
    Real.log_mul hρ.ne' hσ.ne']
  unfold cfnDistance
  ring

theorem jc_gap_scaling (x y z : ℝ) :
    jcLowerGap x y z = (3/2 : ℝ)*lowerGap x y z ∧
      jcUpperGap x y z = (3/2 : ℝ)*upperGap x y z := by
  simp only [jcLowerGap, jcUpperGap, lowerGap, upperGap]
  constructor <;> ring

theorem jc_gap_comparisons (x y z : ℝ) :
    (jcLowerGap x y z < jcUpperGap x y z ↔ lowerGap x y z < upperGap x y z) ∧
    (jcUpperGap x y z < jcLowerGap x y z ↔ upperGap x y z < lowerGap x y z) ∧
    (jcLowerGap x y z = jcUpperGap x y z ↔ lowerGap x y z = upperGap x y z) := by
  obtain ⟨hL,hU⟩ := jc_gap_scaling x y z
  rw [hL,hU]
  have h : (0 : ℝ) < 3/2 := by norm_num
  exact ⟨mul_lt_mul_left h, mul_lt_mul_left h, mul_left_cancel_iff_of_pos h⟩

end FourCycleCalibration
