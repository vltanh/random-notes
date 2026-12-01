import FourCycleCalibration.Model

set_option autoImplicit false

namespace FourCycleCalibration

theorem gap_comparisons {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (lowerGap x y z < upperGap x y z ↔ max x y*z < (min x y)^2) ∧
    (upperGap x y z < lowerGap x y z ↔ (min x y)^2 < max x y*z) ∧
    (lowerGap x y z = upperGap x y z ↔ max x y*z = (min x y)^2) := by
  have hm : 0 < min x y := lt_min hx hy
  have hM : 0 < max x y := lt_of_lt_of_le hx (le_max_left _ _)
  have hprod : 0 < max x y*z := mul_pos hM hz
  have hsq : 0 < (min x y)^2 := pow_pos hm 2
  have heq : Real.log (max x y*z) = Real.log (max x y)+Real.log z :=
    Real.log_mul hM.ne' hz.ne'
  have hpow : Real.log ((min x y)^2) = 2*Real.log (min x y) := by
    norm_num [Real.log_pow]
  have hc : Real.log (max x y)+Real.log z < 2*Real.log (min x y) ↔
      max x y*z < (min x y)^2 := by
    rw [← heq, ← hpow]
    exact Real.log_lt_log_iff hprod hsq
  have hc' : 2*Real.log (min x y) < Real.log (max x y)+Real.log z ↔
      (min x y)^2 < max x y*z := by
    rw [← heq, ← hpow]
    exact Real.log_lt_log_iff hsq hprod
  have h₁ : lowerGap x y z < upperGap x y z ↔ max x y*z < (min x y)^2 := by
    unfold lowerGap upperGap
    constructor
    · intro h
      exact hc.mp (by linarith)
    · intro h
      have hh := hc.mpr h
      linarith
  have h₂ : upperGap x y z < lowerGap x y z ↔ (min x y)^2 < max x y*z := by
    unfold lowerGap upperGap
    constructor
    · intro h
      exact hc'.mp (by linarith)
    · intro h
      have hh := hc'.mpr h
      linarith
  refine ⟨h₁,h₂,?_⟩
  constructor
  · intro h
    rcases lt_trichotomy (max x y*z) ((min x y)^2) with hlt | he | hgt
    · have hh := h₁.mpr hlt
      linarith
    · exact he
    · have hh := h₂.mpr hgt
      linarith
  · intro h
    rcases lt_trichotomy (lowerGap x y z) (upperGap x y z) with hlt | he | hgt
    · have hh := h₁.mp hlt
      linarith
    · exact he
    · have hh := h₂.mp hgt
      linarith

theorem complete_cycle_region {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    lowerGap x y z < upperGap x y z ↔ y*z < x^2 ∧ x*z < y^2 := by
  rw [(gap_comparisons hx hy hz).1]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy,max_eq_right hxy]
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right hxy hz.le
      have hs : x^2 ≤ y^2 := by nlinarith
      exact ⟨h,by linarith⟩
    · exact fun h => h.1
  · rw [min_eq_right hyx,max_eq_left hyx]
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right hyx hz.le
      have hs : y^2 ≤ x^2 := by nlinarith
      exact ⟨by linarith,h⟩
    · exact fun h => h.2

theorem sorted_distance_sums {x y z : ℝ}
    (hz : 0 < z) (hzx : z ≤ x) (hzy : z ≤ y) :
    -Real.log (max x y)/2 ≤ -Real.log (min x y)/2 ∧
      -Real.log (min x y)/2 ≤ -Real.log z/2 := by
  have hx : 0 < x := lt_of_lt_of_le hz hzx
  have hy : 0 < y := lt_of_lt_of_le hz hzy
  have hm : 0 < min x y := lt_min hx hy
  have hM : 0 < max x y := lt_of_lt_of_le hx (le_max_left _ _)
  have h₁ := (Real.log_le_log_iff hm hM).mpr (min_le_max x y)
  have h₂ := (Real.log_le_log_iff hz hm).mpr (le_min hzx hzy)
  constructor <;> linarith

theorem scale_invariant_region {x y z k : ℝ} (hk : 0 < k) :
    ((k*y)*(k*z) < (k*x)^2 ∧ (k*x)*(k*z) < (k*y)^2) ↔
      (y*z < x^2 ∧ x*z < y^2) := by
  have hk2 : 0 < k^2 := pow_pos hk 2
  have hx : (k*y)*(k*z) < (k*x)^2 ↔ y*z < x^2 := by
    have hi : (k*y)*(k*z) = k^2*(y*z) := by ring
    have hj : (k*x)^2 = k^2*x^2 := by ring
    rw [hi,hj,mul_lt_mul_left hk2]
  have hy : (k*x)*(k*z) < (k*y)^2 ↔ x*z < y^2 := by
    have hi : (k*x)*(k*z) = k^2*(x*z) := by ring
    have hj : (k*y)^2 = k^2*y^2 := by ring
    rw [hi,hj,mul_lt_mul_left hk2]
  exact and_congr hx hy

theorem symmetric_identities (q r g : ℝ) :
    X q q r r g = q*r*(g+(1-g)*q^2) ∧
    Y q q r r g = q*r*((1-g)+g*q^2) ∧
    Z q q r r g = q^3*r ∧
    (X q q r r g)^2-Y q q r r g*Z q q r r g =
      (q*r)^2*(1-q^2)*symmetricBoundary q g ∧
    Y q q r r g-X q q r r g = q*r*(1-2*g)*(1-q^2) := by
  repeat' constructor <;> unfold X Y Z symmetricBoundary <;> ring

theorem symmetric_phase {q r g : ℝ}
    (hq : 0 < q) (hq' : q < 1) (hr : 0 < r)
    (hg : 0 < g) (hg' : g ≤ 1/2) :
    (lowerGap (X q q r r g) (Y q q r r g) (Z q q r r g) <
       upperGap (X q q r r g) (Y q q r r g) (Z q q r r g) ↔
       0 < symmetricBoundary q g) ∧
    (upperGap (X q q r r g) (Y q q r r g) (Z q q r r g) <
       lowerGap (X q q r r g) (Y q q r r g) (Z q q r r g) ↔
       symmetricBoundary q g < 0) ∧
    (lowerGap (X q q r r g) (Y q q r r g) (Z q q r r g) =
       upperGap (X q q r r g) (Y q q r r g) (Z q q r r g) ↔
       symmetricBoundary q g = 0) := by
  obtain ⟨hz,hzx,hzy⟩ := positive_cycle_products hq hq' hq hq' hr hr hg (by linarith)
  have hx := lt_trans hz hzx
  have hy := lt_trans hz hzy
  obtain ⟨_,_,_,hid,hord⟩ := symmetric_identities q r g
  have hq2 : 0 < 1-q^2 := by nlinarith
  have hfac : 0 < (q*r)^2*(1-q^2) := by positivity
  have hg2 : 0 ≤ 1-2*g := by linarith
  have hnon : 0 ≤ q*r*(1-2*g)*(1-q^2) := by positivity
  have hxy : X q q r r g ≤ Y q q r r g := by linarith
  have h := gap_comparisons hx hy hz
  rw [min_eq_left hxy,max_eq_right hxy] at h
  refine ⟨?_,?_,?_⟩
  · rw [h.1]
    constructor
    · intro hh
      have hp : 0 < (q*r)^2*(1-q^2)*symmetricBoundary q g := by linarith
      have hp' : (q*r)^2*(1-q^2)*0 <
          (q*r)^2*(1-q^2)*symmetricBoundary q g := by
        simpa only [mul_zero] using hp
      exact (mul_lt_mul_left hfac).mp hp'
    · intro hh
      have hp := mul_pos hfac hh
      linarith
  · rw [h.2.1]
    constructor
    · intro hh
      have hp : (q*r)^2*(1-q^2)*symmetricBoundary q g < 0 := by linarith
      have hp' : (q*r)^2*(1-q^2)*symmetricBoundary q g <
          (q*r)^2*(1-q^2)*0 := by simpa only [mul_zero] using hp
      exact (mul_lt_mul_left hfac).mp hp'
    · intro hh
      have hp := mul_neg_of_pos_of_neg hfac hh
      linarith
  · rw [h.2.2]
    constructor
    · intro hh
      have hp : (q*r)^2*(1-q^2)*symmetricBoundary q g = 0 := by linarith
      exact (mul_eq_zero.mp hp).resolve_left hfac.ne'
    · intro hh
      rw [hh,mul_zero] at hid
      linarith

theorem uniform_failure_family {q g : ℝ}
    (hq : 1/3 ≤ q) (hq' : q < 1) (hg : 0 < g) (hg' : g ≤ 1/8) :
    symmetricBoundary q g ≤ -31/576 := by
  have hq0 : 0 < q := by linarith
  have hq2 : 1/9 ≤ q^2 := by nlinarith
  have hg2 : g^2 ≤ 1/64 := by nlinarith
  have hA : g^2*(1-q^2) ≤ 1/64 := by
    calc
      g^2*(1-q^2) ≤ g^2 := mul_le_of_le_one_right (sq_nonneg g) (by nlinarith [sq_nonneg q])
      _ ≤ 1/64 := hg2
  have hB : q^2*(3*g-1) ≤ -5/72 := by
    calc
      q^2*(3*g-1) ≤ q^2*(-5/8) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q)
      _ ≤ (1/9)*(-5/8) := mul_le_mul_of_nonpos_right hq2 (by norm_num)
      _ = -5/72 := by ring
  unfold symmetricBoundary
  linarith

theorem exact_wrong_tree_witness :
    X (1/2) (1/2) (1/2) (1/2) (1/10) = 13/160 ∧
    Y (1/2) (1/2) (1/2) (1/2) (1/10) = 37/160 ∧
    Z (1/2) (1/2) (1/2) (1/2) (1/10) = 10/160 ∧
    (13/160 : ℝ) < 37/160 ∧
    upperGap (13/160) (37/160) (10/160) <
      lowerGap (13/160) (37/160) (10/160) := by
  norm_num [X,Y,Z]
  exact (gap_comparisons (by norm_num : 0 < (13/160 : ℝ))
    (by norm_num : 0 < (37/160 : ℝ)) (by norm_num : 0 < (10/160 : ℝ))).2.1.mpr
      (by norm_num)



theorem source_cycle_call {x y z : ℝ}
    (h : lowerGap x y z < upperGap x y z) :
    sourceDecision x y z = .cycle := by
  simp [sourceDecision,ne_of_lt h,not_lt_of_ge h.le]

theorem source_tree_call {x y z : ℝ}
    (h : upperGap x y z < lowerGap x y z) (hxy : x < y) :
    sourceDecision x y z = .treeY := by
  simp [sourceDecision,ne_of_gt h,h,hxy]

theorem source_treeX_call {x y z : ℝ}
    (h : upperGap x y z < lowerGap x y z) (hyx : y ≤ x) :
    sourceDecision x y z = .treeX := by
  simp [sourceDecision,ne_of_gt h,h,not_lt_of_ge hyx]

theorem source_tie_call {x y z : ℝ}
    (h : lowerGap x y z = upperGap x y z) :
    sourceDecision x y z = .allThree := by
  simp [sourceDecision,h]

theorem witness_algorithm_output :
    sourceDecision (13/160) (37/160) (10/160) = .treeY := by
  have h := exact_wrong_tree_witness
  exact source_tree_call h.2.2.2.2 h.2.2.2.1

end FourCycleCalibration
