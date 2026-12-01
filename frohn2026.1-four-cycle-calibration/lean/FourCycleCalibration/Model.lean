import FourCycleCalibration.Defs

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FourCycleCalibration

theorem kernel_nonnegative {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Bit) :
    0 ≤ cfnKernel t x y := by
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht'
  unfold cfnKernel
  split_ifs <;> positivity

/-- Summing the uniform root inserted on AB gives the displayed-tree edge
with fidelity `s*t`. This is the exact finite-state root-placement identity. -/
theorem root_on_ab_identity (s t : ℝ) (x y : Bit) :
    (∑ r : Bit, (1/2 : ℝ)*cfnKernel s r x*cfnKernel t r y) =
      (1/2 : ℝ)*cfnKernel (s*t) y x := by
  fin_cases x <;> fin_cases y <;>
    norm_num [cfnKernel, Fin.sum_univ_succ] <;> ring

theorem literal_normalization (a b c d g : ℝ) (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      mixtureLaw a b c d g p s₀ s₁ s₂ s₃) = 1 := by
  norm_num [mixtureLaw, tree1Law, tree2Law, cfnKernel, Fin.sum_univ_succ] <;> ring

theorem literal_correlation_formulas (a b c d g : ℝ) (p : Leaf → ℝ) (i : Pair) :
    literalCorrelation a b c d g p i = correlations a b c d g p i := by
  fin_cases i <;>
    norm_num [literalCorrelation, correlations, pairs, mixtureLaw, tree1Law,
      tree2Law, cfnKernel, Fin.sum_univ_succ] <;> ring

theorem literal_product_formulas (a b c d g : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (literalCorrelation a b c d g p) i =
      pendantFactor p * ![X a b c d g,Y a b c d g,Z a b c d g] i := by
  unfold pairProducts
  simp_rw [literal_correlation_formulas]
  fin_cases i <;> norm_num [pairProducts, correlations, pendantFactor, X, Y, Z] <;> ring

/-- At the ordinary displayed-tree endpoint, the two cross-split products
coincide. Suppressing A and D leaves internal fidelity `b`. -/
theorem ordinary_tree_product_formula (a b c d : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (literalCorrelation a b c d 1 p) i =
      (pendantFactor p*a*c) * ![1,b^2,b^2] i := by
  rw [literal_product_formulas]
  fin_cases i <;> norm_num [X,Y,Z] <;> ring

theorem product_gap_identities (a b c d g : ℝ) :
    X a b c d g-Z a b c d g = g*a*c*(1-b^2) ∧
    Y a b c d g-Z a b c d g = (1-g)*b*d*(1-a^2) := by
  constructor <;> unfold X Y Z <;> ring

theorem positive_cycle_products {a b c d g : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hg' : g < 1) :
    0 < Z a b c d g ∧ Z a b c d g < X a b c d g ∧
      Z a b c d g < Y a b c d g := by
  have hg1 : 0 < 1-g := sub_pos.mpr hg'
  have ha2 : 0 < 1-a^2 := by nlinarith
  have hb2 : 0 < 1-b^2 := by nlinarith
  have hz : 0 < Z a b c d g := by unfold Z; positivity
  obtain ⟨hx,hy⟩ := product_gap_identities a b c d g
  have hx' : 0 < g*a*c*(1-b^2) := by positivity
  have hy' : 0 < (1-g)*b*d*(1-a^2) := by positivity
  exact ⟨hz,by linarith,by linarith⟩

theorem mixture_law_nonnegative {a b c d g : ℝ} (p : Leaf → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s₀ s₁ s₂ s₃ : Bit) : 0 ≤ mixtureLaw a b c d g p s₀ s₁ s₂ s₃ := by
  have hg1 : 0 ≤ 1-g := sub_nonneg.mpr hg'
  have ht1 : 0 ≤ tree1Law a b c p s₀ s₁ s₂ s₃ := by
    unfold tree1Law
    apply Finset.sum_nonneg
    intro u₀ _
    apply Finset.sum_nonneg
    intro u₁ _
    apply Finset.sum_nonneg
    intro u₂ _
    apply Finset.sum_nonneg
    intro u₃ _
    have hkA := kernel_nonnegative ha ha' u₁ u₀
    have hkB := kernel_nonnegative hb hb' u₁ u₂
    have hkC := kernel_nonnegative hc hc' u₂ u₃
    have hkP0 := kernel_nonnegative (hp 0).1 (hp 0).2 u₀ s₀
    have hkP1 := kernel_nonnegative (hp 1).1 (hp 1).2 u₁ s₁
    have hkP2 := kernel_nonnegative (hp 2).1 (hp 2).2 u₂ s₂
    have hkP3 := kernel_nonnegative (hp 3).1 (hp 3).2 u₃ s₃
    positivity
  have ht2 : 0 ≤ tree2Law a b d p s₀ s₁ s₂ s₃ := by
    unfold tree2Law
    apply Finset.sum_nonneg
    intro u₀ _
    apply Finset.sum_nonneg
    intro u₁ _
    apply Finset.sum_nonneg
    intro u₂ _
    apply Finset.sum_nonneg
    intro u₃ _
    have hkA := kernel_nonnegative ha ha' u₁ u₀
    have hkB := kernel_nonnegative hb hb' u₁ u₂
    have hkD := kernel_nonnegative hd hd' u₀ u₃
    have hkP0 := kernel_nonnegative (hp 0).1 (hp 0).2 u₀ s₀
    have hkP1 := kernel_nonnegative (hp 1).1 (hp 1).2 u₁ s₁
    have hkP2 := kernel_nonnegative (hp 2).1 (hp 2).2 u₂ s₂
    have hkP3 := kernel_nonnegative (hp 3).1 (hp 3).2 u₃ s₃
    positivity
  unfold mixtureLaw
  exact add_nonneg (mul_nonneg hg ht1) (mul_nonneg hg1 ht2)

end FourCycleCalibration
