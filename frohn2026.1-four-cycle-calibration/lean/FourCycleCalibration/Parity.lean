import FourCycleCalibration.ParityDefs
import FourCycleCalibration.Risk

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FourCycleCalibration

theorem fourth_probability_identity (L : Bit → Bit → Bit → Bit → ℝ)
    (hL : (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      L s₀ s₁ s₂ s₃) = 1) : fourMoment L = 1-2*oddMass L := by
  norm_num [fourMoment, oddMass, siteSign, bitSign, Fin.sum_univ_succ] at *
  linarith

theorem literal_fourth_formula (a b c d g : ℝ) (p : Leaf → ℝ) :
    fourMoment (mixtureLaw a b c d g p) = pendantFactor p*fourthCore a b c d g := by
  norm_num [fourMoment, siteSign, bitSign, mixtureLaw, tree1Law, tree2Law,
    cfnKernel, pendantFactor, fourthCore, Fin.sum_univ_succ] <;> ring

theorem fourth_gap_identities (a b c d g : ℝ) :
    fourthCore a b c d g-X a b c d g = (1-g)*b*d*(1-a^2) ∧
    fourthCore a b c d g-Y a b c d g = g*a*c*(1-b^2) ∧
    fourthCore a b c d g+Z a b c d g = X a b c d g+Y a b c d g := by
  repeat' constructor <;> unfold fourthCore X Y Z <;> ring

theorem ordered_parity_gap {m x y z k : ℝ}
    (hk : 0 ≤ k) (hzx : z ≤ x) (hzy : z ≤ y) (hm : m+z=x+y) :
    parityScore (k*m) (k*x) (k*y) (k*z) = k*min (x-z) (y-z) := by
  have hm' : m = x+y-z := by linarith
  unfold parityScore maximum3
  rw [max_eq_left (mul_le_mul_of_nonneg_left hzy hk)]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right (mul_le_mul_of_nonneg_left hxy hk),
      min_eq_left (sub_le_sub_right hxy z), hm']
    ring
  · rw [max_eq_left (mul_le_mul_of_nonneg_left hyx hk),
      min_eq_right (sub_le_sub_right hyx z), hm']
    ring

theorem sunlet_parity_gap {a b c d g k : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hg' : g < 1) (hk : 0 < k) :
    parityScore (k*fourthCore a b c d g)
      (k*X a b c d g) (k*Y a b c d g) (k*Z a b c d g) =
        k*min (g*a*c*(1-b^2)) ((1-g)*b*d*(1-a^2)) ∧
    0 < parityScore (k*fourthCore a b c d g)
      (k*X a b c d g) (k*Y a b c d g) (k*Z a b c d g) := by
  obtain ⟨hz,hzx,hzy⟩ := positive_cycle_products ha ha' hb hb' hc hd hg hg'
  have hid := (fourth_gap_identities a b c d g).2.2
  have he := ordered_parity_gap hk.le hzx.le hzy.le hid
  rw [(product_gap_identities a b c d g).1,
    (product_gap_identities a b c d g).2] at he
  refine ⟨he, ?_⟩
  rw [he]
  have hA : 0 < 1-a^2 := by nlinarith
  have hB : 0 < 1-b^2 := by nlinarith
  have hG : 0 < 1-g := sub_pos.mpr hg'
  exact mul_pos hk (lt_min (by positivity) (by positivity))

/-- A matching quartet product is sufficient for the nonpositive null score;
    the statement includes any position of that product and any ordering. -/
theorem matched_product_score_nonpositive {m x y z : ℝ}
    (hm : m=x ∨ m=y ∨ m=z) : parityScore m x y z ≤ 0 := by
  have hx : x ≤ maximum3 x y z := le_max_left _ _
  have hy : y ≤ maximum3 x y z := le_trans (le_max_left y z) (le_max_right x _)
  have hz : z ≤ maximum3 x y z := le_trans (le_max_right y z) (le_max_right x _)
  unfold parityScore
  rcases hm with h | h | h <;> linarith

theorem maximum_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |maximum3 x y z-maximum3 X Y Z| ≤ δ := by
  have hyz := (abs_max_sub_max_le_max y z Y Z).trans (max_le hy hz)
  exact (abs_max_sub_max_le_max x (max y z) X (max Y Z)).trans (max_le hx hyz)

theorem parity_score_error {m M x y z X Y Z η : ℝ}
    (hm : |m-M| ≤ 2*η) (hx : |x-X| ≤ 4*η)
    (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η) :
    |parityScore m x y z-parityScore M X Y Z| ≤ 6*η := by
  have he := maximum_error hx hy hz
  have hid : parityScore m x y z-parityScore M X Y Z =
      (m-M)-(maximum3 x y z-maximum3 X Y Z) := by unfold parityScore; ring
  rw [hid]
  calc
    |(m-M)-(maximum3 x y z-maximum3 X Y Z)| ≤
      |m-M|+|maximum3 x y z-maximum3 X Y Z| := abs_sub _ _
    _ ≤ 2*η+4*η := add_le_add hm he
    _ = 6*η := by ring

theorem parity_certificate {m M x y z X Y Z η : ℝ}
    (hm : |m-M| ≤ 2*η) (hx : |x-X| ≤ 4*η)
    (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η) :
    (parityCertificate η m x y z → 0 < parityScore M X Y Z) ∧
    (12*η < parityScore M X Y Z → parityCertificate η m x y z) ∧
    (parityScore M X Y Z ≤ 0 → ¬parityCertificate η m x y z) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (parity_score_error hm hx hy hz)
  unfold parityCertificate
  constructor
  · intro h
    linarith
  constructor
  · intro h
    linarith
  · intro h hc
    linarith

theorem finite_index_event_bound {I Ω : Type*} [Fintype I] [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) (F : I → Ω → Prop)
    (hcover : ∀ ω, E ω → ∃ i, F i ω) :
    finiteRisk μ E ≤ ∑ i : I, finiteRisk μ (F i) := by
  classical
  unfold finiteRisk
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω hω
  have hn : ∀ i ∈ (Finset.univ : Finset I),
      0 ≤ (if F i ω then μ ω else 0) := by
    intro i hi
    split_ifs <;> simp_all
  by_cases hE : E ω
  · obtain ⟨i,hi⟩ := hcover ω hE
    have h := Finset.single_le_sum hn (Finset.mem_univ i)
    simpa only [if_pos hE,if_pos hi] using h
  · simp only [if_neg hE]
    exact Finset.sum_nonneg hn

/-- The seventh observable is the odd-parity frequency. As in the six-event
    theorem, the seven Hoeffding inequalities are explicit external premises. -/
theorem parity_concentration_transfer {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (observed : Ω → Fin 7 → ℝ) (population : Fin 7 → ℝ)
    (Failure : Ω → Prop) (k η : ℝ)
    (hgood : ∀ ω, (∀ i, |observed ω i-population i| ≤ η) → ¬Failure ω)
    (hHoeffding : ∀ i : Fin 7,
      finiteRisk μ (fun ω => η < |observed ω i-population i|) ≤
        2*Real.exp (-2*k*η^2)) :
    finiteRisk μ Failure ≤ 14*Real.exp (-2*k*η^2) := by
  classical
  have hcover : ∀ ω, Failure ω → ∃ i : Fin 7,
      η < |observed ω i-population i| := by
    intro ω hf
    by_contra hno
    push_neg at hno
    exact hgood ω hno hf
  calc
    finiteRisk μ Failure ≤ ∑ i : Fin 7,
        finiteRisk μ (fun ω => η < |observed ω i-population i|) :=
      finite_index_event_bound μ hμ Failure _ hcover
    _ ≤ ∑ i : Fin 7, 2*Real.exp (-2*k*η^2) :=
      Finset.sum_le_sum (fun i hi => hHoeffding i)
    _ = 14*Real.exp (-2*k*η^2) := by norm_num [Fin.sum_univ_succ] <;> ring

end FourCycleCalibration
