import FourCycleCalibration.TriangleDefs
import FourCycleCalibration.Model
import FourCycleCalibration.DNA
import FourCycleCalibration.Parity

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FourCycleCalibration

theorem triangle_literal_normalization (a b c e g : ℝ) (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      triangleLaw a b c e g p s₀ s₁ s₂ s₃) = 1 := by
  norm_num [triangleLaw, cfnKernel, Fin.sum_univ_succ] <;> ring

theorem triangle_law_nonnegative {a b c e g : ℝ} (p : Leaf → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s₀ s₁ s₂ s₃ : Bit) : 0 ≤ triangleLaw a b c e g p s₀ s₁ s₂ s₃ := by
  have hg1 : 0 ≤ 1-g := sub_nonneg.mpr hg'
  unfold triangleLaw
  apply Finset.sum_nonneg
  intro u₀ _
  apply Finset.sum_nonneg
  intro u₁ _
  apply Finset.sum_nonneg
  intro u₂ _
  apply Finset.sum_nonneg
  intro h _
  have hkA := kernel_nonnegative ha ha' u₀ u₁
  have hkB := kernel_nonnegative hb hb' u₁ u₂
  have hkC := kernel_nonnegative hc hc' u₀ u₂
  have hkE := kernel_nonnegative he he' u₂ h
  have hkP0 := kernel_nonnegative (hp 0).1 (hp 0).2 u₀ s₀
  have hkP1 := kernel_nonnegative (hp 1).1 (hp 1).2 u₁ s₁
  have hkP2 := kernel_nonnegative (hp 2).1 (hp 2).2 h s₂
  have hkP3 := kernel_nonnegative (hp 3).1 (hp 3).2 h s₃
  positivity

theorem triangle_literal_correlations (a b c e g : ℝ) (p : Leaf → ℝ) (i : Pair) :
    lawCorrelation (triangleLaw a b c e g p) i = triangleCorrelations a b c e g p i := by
  fin_cases i <;>
    norm_num [lawCorrelation, triangleCorrelations, triangleU, triangleV, pairs,
      triangleLaw, cfnKernel, Fin.sum_univ_succ] <;> ring

theorem triangle_product_formulas (a b c e g : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (lawCorrelation (triangleLaw a b c e g p)) i =
      pendantFactor p * ![a,e^2*triangleU a b c g*triangleV a b c g,
        e^2*triangleU a b c g*triangleV a b c g] i := by
  unfold pairProducts
  simp_rw [triangle_literal_correlations]
  fin_cases i <;> norm_num [triangleCorrelations, pendantFactor] <;> ring

theorem correlation_swap_middle (L : Bit → Bit → Bit → Bit → ℝ) (i : Pair) :
    lawCorrelation (swapMiddleLaw L) i = lawCorrelation L (swapMiddlePair i) := by
  fin_cases i <;>
    norm_num [lawCorrelation, swapMiddleLaw, swapMiddlePair, pairs, Fin.sum_univ_succ] <;>
    ring

theorem triangle_witness_correlations (i : Pair) :
    triangleWitnessCorrelations i = collisionCorrelations i := by
  unfold triangleWitnessCorrelations triangleWitnessLaw
  rw [triangle_literal_correlations]
  fin_cases i <;>
    norm_num [triangleCorrelations, triangleU, triangleV,
      triangleWitnessPendants, collisionCorrelations]

theorem sunlet_witness_correlations (i : Pair) :
    sunletWitnessCorrelations i = collisionCorrelations i := by
  unfold sunletWitnessCorrelations sunletWitnessLaw
  rw [correlation_swap_middle]
  change literalCorrelation (1/7) (1/7) (7/25) (7/25) (1/2)
      (fun _ => 1/2) (swapMiddlePair i) = collisionCorrelations i
  rw [literal_correlation_formulas]
  fin_cases i <;> norm_num [correlations, swapMiddlePair, collisionCorrelations]

theorem pair_summary_collision : triangleWitnessCorrelations = sunletWitnessCorrelations := by
  funext i
  rw [triangle_witness_correlations, sunlet_witness_correlations]

theorem collision_products (i : Fin 3) :
    pairProducts triangleWitnessCorrelations i = ![(1/19600 : ℝ),1/784,1/784] i := by
  unfold pairProducts
  simp_rw [triangle_witness_correlations]
  fin_cases i <;> norm_num [collisionCorrelations]

theorem collision_parameters_positive (i : Fin 10) :
    0 < collisionParameters i ∧ collisionParameters i < 1 := by
  fin_cases i <;> norm_num [collisionParameters]

theorem triangle_witness_law_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < triangleWitnessLaw s₀ s₁ s₂ s₃ := by
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;>
    norm_num [triangleWitnessLaw, triangleLaw, triangleWitnessPendants,
      cfnKernel, Fin.sum_univ_succ]

theorem sunlet_witness_law_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < sunletWitnessLaw s₀ s₁ s₂ s₃ := by
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;>
    norm_num [sunletWitnessLaw, swapMiddleLaw, mixtureLaw, tree1Law, tree2Law,
      cfnKernel, Fin.sum_univ_succ]

/-- Equality of the literal two-taxon marginals, not just their contrasts. -/
theorem collision_pair_marginals (i : Pair) (x y : Bit) :
    lawPairMarginal triangleWitnessLaw i x y =
      (1/2 : ℝ)*cfnKernel (collisionCorrelations i) x y ∧
    lawPairMarginal sunletWitnessLaw i x y =
      (1/2 : ℝ)*cfnKernel (collisionCorrelations i) x y := by
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    norm_num [lawPairMarginal, pairs, triangleWitnessLaw, triangleLaw,
      triangleWitnessPendants, sunletWitnessLaw, swapMiddleLaw, mixtureLaw,
      tree1Law, tree2Law, collisionCorrelations, cfnKernel, Fin.sum_univ_succ]

/-- This excludes exact decoding from the population vector. It makes no
    assertion about methods using the full site law or sampling fluctuations. -/
theorem no_pair_summary_decoder {Y : Type*} (f : (Pair → ℝ) → Y)
    {triangleLabel cycleLabel : Y} (h : triangleLabel ≠ cycleLabel) :
    ¬ (f triangleWitnessCorrelations = triangleLabel ∧
      f sunletWitnessCorrelations = cycleLabel) := by
  rintro ⟨ht,hc⟩
  apply h
  calc
    triangleLabel = f triangleWitnessCorrelations := ht.symm
    _ = f sunletWitnessCorrelations := congrArg f pair_summary_collision
    _ = cycleLabel := hc

/-- The corresponding uniform-root JC pair kernels agree. The standard
    path-composition and mixture bridge is `jc_kernel_composition` and
    `jc_kernel_mixture`; no graph-indexed JC site law is defined here. -/
theorem jc_pair_marginal_collision (i : Pair) (x y : DNABase) :
    (1/4 : ℝ)*jcKernel (triangleWitnessCorrelations i) x y =
      (1/4 : ℝ)*jcKernel (sunletWitnessCorrelations i) x y := by
  rw [triangle_witness_correlations, sunlet_witness_correlations]

theorem triangle_fourth_moment (a b c e g : ℝ) (p : Leaf → ℝ) :
    fourMoment (triangleLaw a b c e g p) = pendantFactor p*a := by
  norm_num [fourMoment, siteSign, bitSign, triangleLaw, cfnKernel, pendantFactor,
    Fin.sum_univ_succ] <;> ring

theorem triangle_fourth_is_cherry_product (a b c e g : ℝ) (p : Leaf → ℝ) :
    fourMoment (triangleLaw a b c e g p) =
      pairProducts (lawCorrelation (triangleLaw a b c e g p)) 0 := by
  rw [triangle_fourth_moment, triangle_product_formulas]
  norm_num

theorem triangle_parity_score_nonpositive (a b c e g : ℝ) (p : Leaf → ℝ) :
    parityScore (fourMoment (triangleLaw a b c e g p))
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 0)
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 1)
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 2) ≤ 0 := by
  apply matched_product_score_nonpositive
  exact Or.inl (triangle_fourth_is_cherry_product a b c e g p)

theorem fourth_swap_middle (L : Bit → Bit → Bit → Bit → ℝ) :
    fourMoment (swapMiddleLaw L) = fourMoment L := by
  norm_num [fourMoment, siteSign, bitSign, swapMiddleLaw, Fin.sum_univ_succ] <;> ring

theorem collision_fourth_moments :
    fourMoment triangleWitnessLaw = 1/19600 ∧ fourMoment sunletWitnessLaw = 1/400 := by
  constructor
  · unfold triangleWitnessLaw
    rw [triangle_fourth_moment]
    norm_num [pendantFactor, triangleWitnessPendants]
  · unfold sunletWitnessLaw
    rw [fourth_swap_middle, literal_fourth_formula]
    norm_num [pendantFactor, fourthCore]

/-- The collision concerns pair summaries; its full site laws are distinct. -/
theorem collision_site_laws_differ : triangleWitnessLaw ≠ sunletWitnessLaw := by
  intro h
  have hm := congrArg fourMoment h
  rw [collision_fourth_moments.1, collision_fourth_moments.2] at hm
  norm_num at hm

end FourCycleCalibration
