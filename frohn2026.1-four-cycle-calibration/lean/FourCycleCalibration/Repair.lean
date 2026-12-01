import FourCycleCalibration.Phase

set_option autoImplicit false

namespace FourCycleCalibration

theorem bounded_product_error {a b A B η : ℝ}
    (hη : 0 ≤ η) (hb : |b| ≤ 1) (hA : |A| ≤ 1)
    (haA : |a-A| ≤ 2*η) (hbB : |b-B| ≤ 2*η) :
    |a*b-A*B| ≤ 4*η := by
  have hid : a*b-A*B = (a-A)*b+A*(b-B) := by ring
  rw [hid]
  calc
    |(a-A)*b+A*(b-B)| ≤ |(a-A)*b|+|A*(b-B)| := abs_add _ _
    _ = |a-A|*|b|+|A|*|b-B| := by rw [abs_mul,abs_mul]
    _ ≤ (2*η)*1+1*(2*η) := add_le_add
      (mul_le_mul haA hb (abs_nonneg _) (by positivity))
      (mul_le_mul hA hbB (abs_nonneg _) (by norm_num))
    _ = 4*η := by ring

theorem correlation_error_from_hamming {h H η : ℝ} (he : |h-H| ≤ η) :
    |(1-2*h)-(1-2*H)| ≤ 2*η := by
  have hid : (1-2*h)-(1-2*H) = -2*(h-H) := by ring
  rw [hid,abs_mul]
  norm_num
  linarith

theorem pair_product_error {r R : Pair → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hr : ∀ i, |r i| ≤ 1) (hR : ∀ i, |R i| ≤ 1)
    (he : ∀ i, |r i-R i| ≤ 2*η) (i : Fin 3) :
    |pairProducts r i-pairProducts R i| ≤ 4*η := by
  fin_cases i
  · exact bounded_product_error hη (hr 5) (hR 0) (he 0) (he 5)
  · exact bounded_product_error hη (hr 3) (hR 2) (he 2) (he 3)
  · exact bounded_product_error hη (hr 4) (hR 1) (he 1) (he 4)

theorem minimum_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |minimum3 x y z-minimum3 X Y Z| ≤ δ := by
  have hyz := (abs_min_sub_min_le_max y z Y Z).trans (max_le hy hz)
  exact (abs_min_sub_min_le_max x (min y z) X (min Y Z)).trans (max_le hx hyz)

theorem middle_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |middle3 x y z-middle3 X Y Z| ≤ δ := by
  have hxy := (abs_min_sub_min_le_max x y X Y).trans (max_le hx hy)
  have hXY := (abs_max_sub_max_le_max x y X Y).trans (max_le hx hy)
  have hmid := (abs_min_sub_min_le_max (max x y) z (max X Y) Z).trans (max_le hXY hz)
  exact (abs_max_sub_max_le_max (min x y) (min (max x y) z)
    (min X Y) (min (max X Y) Z)).trans (max_le hxy hmid)

theorem cycle_gap_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |cycleGap x y z-cycleGap X Y Z| ≤ 2*δ := by
  have hmid := middle_error hx hy hz
  have hmin := minimum_error hx hy hz
  have hid : cycleGap x y z-cycleGap X Y Z =
      (middle3 x y z-middle3 X Y Z)-(minimum3 x y z-minimum3 X Y Z) := by
    unfold cycleGap
    ring
  rw [hid]
  calc
    |(middle3 x y z-middle3 X Y Z)-(minimum3 x y z-minimum3 X Y Z)| ≤
        |middle3 x y z-middle3 X Y Z|+|minimum3 x y z-minimum3 X Y Z| := abs_sub _ _
    _ ≤ δ+δ := add_le_add hmid hmin
    _ = 2*δ := by ring

theorem ordered_cycle_gap {x y z : ℝ} (hzx : z ≤ x) (hzy : z ≤ y) :
    cycleGap x y z = min x y-z := by
  have hzM : z ≤ max x y := le_trans hzx (le_max_left _ _)
  have hzm : z ≤ min x y := le_min hzx hzy
  simp [cycleGap,middle3,minimum3,min_eq_right hzy,min_eq_right hzx,
    min_eq_right hzM,max_eq_left hzm]

theorem scaled_cycle_gap {x y z k : ℝ}
    (hk : 0 ≤ k) (hzx : z ≤ x) (hzy : z ≤ y) :
    cycleGap (k*x) (k*y) (k*z) = k*min (x-z) (y-z) := by
  rw [ordered_cycle_gap (mul_le_mul_of_nonneg_left hzx hk)
    (mul_le_mul_of_nonneg_left hzy hk)]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left (mul_le_mul_of_nonneg_left hxy hk),
      min_eq_left (by linarith : x-z ≤ y-z)]
    ring
  · rw [min_eq_right (mul_le_mul_of_nonneg_left hyx hk),
      min_eq_right (by linarith : y-z ≤ x-z)]
    ring

theorem ordinary_tree_gap {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cycleGap k (k*t^2) (k*t^2) = 0 := by
  have ht2 : t^2 ≤ 1 := by nlinarith
  have hkt : k*t^2 ≤ k := mul_le_of_le_one_right hk ht2
  rw [ordered_cycle_gap hkt (le_refl _),min_eq_right hkt]
  ring

/-- Positive certification is safe; absence of the certificate is not a tree certificate. -/
theorem repair_certificate {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η) :
    (cycleCertificate η x y z → 0 < cycleGap X Y Z) ∧
    (16*η < cycleGap X Y Z → cycleCertificate η x y z) ∧
    (cycleGap X Y Z = 0 → ¬cycleCertificate η x y z) := by
  have he := cycle_gap_error hx hy hz
  obtain ⟨hl,hu⟩ := abs_le.mp he
  unfold cycleCertificate
  constructor
  · intro h
    linarith
  constructor
  · intro h
    linarith
  · intro h hc
    linarith

theorem repair_excluded_pair {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η)
    (hgap : 8*η < min X Y-Z) : z < x ∧ z < y := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have hX := min_le_left X Y
  have hY := min_le_right X Y
  constructor <;> linarith

/-- An observed certificate identifies its omitted pairing on the same error event. -/
theorem repair_certified_pair {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η)
    (hgap : 8*η < min x y-z) : Z < X ∧ Z < Y := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have hx' := min_le_left x y
  have hy' := min_le_right x y
  constructor <;> linarith

theorem repair_tree_split {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η)
    (hgap : 8*η < X-max Y Z) : y < x ∧ z < x := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have hY := le_max_left Y Z
  have hZ := le_max_right Y Z
  constructor <;> linarith

end FourCycleCalibration
