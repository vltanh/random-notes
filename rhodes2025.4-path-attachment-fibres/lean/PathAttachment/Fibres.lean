import PathAttachment.Defs

noncomputable section

namespace PathAttachment

theorem atom_point_interior (t : ℕ → ℝ) (ht : StrictMono t)
    (a : Atom) (ha : a.Positive) :
    t a.edge < a.point t ∧ a.point t < t (a.edge + 1) := by
  have hw : 0 < a.weight := add_pos ha.1 ha.2
  have hg : t a.edge < t (a.edge + 1) := ht (by omega)
  dsimp [Atom.point]
  constructor
  · apply (lt_div_iff₀ hw).2
    dsimp [Atom.weight]
    nlinarith [mul_pos ha.2 (sub_pos.mpr hg)]
  · apply (div_lt_iff₀ hw).2
    dsimp [Atom.weight]
    nlinarith [mul_pos ha.1 (sub_pos.mpr hg)]

theorem atom_physical_distance (t : ℕ → ℝ) (ht : StrictMono t)
    (a : Atom) (ha : a.Positive) (j : ℕ) :
    a.weight * |a.point t - t j| = a.potential t j := by
  have hw : 0 < a.weight := add_pos ha.1 ha.2
  have hp := atom_point_interior t ht a ha
  have hid : a.weight * a.point t =
      a.left * t a.edge + a.right * t (a.edge + 1) := by
    dsimp [Atom.point]
    field_simp [ne_of_gt hw]
  by_cases hj : j ≤ a.edge
  · have hj0 : t j ≤ t a.edge := ht.monotone hj
    have hj1 : t j ≤ t (a.edge + 1) := ht.monotone (by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ a.point t - t j)]
    unfold Atom.potential
    rw [abs_of_nonneg (sub_nonneg.mpr hj0), abs_of_nonneg (sub_nonneg.mpr hj1)]
    dsimp [Atom.weight] at *
    nlinarith
  · have hj0 : t a.edge ≤ t j := ht.monotone (by omega)
    have hj1 : t (a.edge + 1) ≤ t j := ht.monotone (by omega)
    rw [abs_of_nonpos (by linarith : a.point t - t j ≤ 0)]
    unfold Atom.potential
    rw [abs_of_nonpos (sub_nonpos.mpr hj0), abs_of_nonpos (sub_nonpos.mpr hj1)]
    dsimp [Atom.weight] at *
    nlinarith

theorem atom_prefix_step (a : Atom) (j : ℕ) :
    a.prefix (j + 1) - a.prefix j = a.mass (j + 1) := by
  unfold Atom.prefix Atom.mass
  split_ifs <;> first | omega | ring

theorem atom_prefix_zero (a : Atom) : a.prefix 0 = a.mass 0 := by
  unfold Atom.prefix Atom.mass
  by_cases h : a.edge = 0
  · simp [h]
  · simp [h, Nat.pos_of_ne_zero h]

theorem atom_prefix_end (a : Atom) (n : ℕ) (hn : a.edge < n) :
    a.prefix (n - 1) = a.weight - a.mass n := by
  unfold Atom.prefix Atom.mass Atom.weight
  split_ifs <;> first | omega | ring

theorem knot_step (t : ℕ → ℝ) (ht : StrictMono t) (i j : ℕ) :
    |t i - t (j + 1)| - |t i - t j| =
      (if i ≤ j then 1 else -1) * (t (j + 1) - t j) := by
  by_cases hij : i ≤ j
  · have hi0 : t i ≤ t j := ht.monotone hij
    have hi1 : t i ≤ t (j + 1) := ht.monotone (by omega)
    rw [if_pos hij, abs_of_nonpos (sub_nonpos.mpr hi1),
      abs_of_nonpos (sub_nonpos.mpr hi0)]
    ring
  · have hi0 : t j ≤ t i := ht.monotone (by omega)
    have hi1 : t (j + 1) ≤ t i := ht.monotone (by omega)
    rw [if_neg hij, abs_of_nonneg (sub_nonneg.mpr hi1),
      abs_of_nonneg (sub_nonneg.mpr hi0)]
    ring

theorem atom_potential_step (t : ℕ → ℝ) (ht : StrictMono t) (a : Atom) (j : ℕ) :
    a.potential t (j + 1) - a.potential t j =
      (2 * a.prefix j - a.weight) * (t (j + 1) - t j) := by
  have h0 := knot_step t ht a.edge j
  have h1 := knot_step t ht (a.edge + 1) j
  unfold Atom.potential Atom.prefix Atom.weight
  split_ifs at * <;> nlinarith

theorem slope_formula {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (j : ℕ) :
    slope t c A j = 2 * prefix A j - weight A := by
  have hg : t (j + 1) - t j ≠ 0 := ne_of_gt (sub_pos.mpr (ht (by omega)))
  unfold slope profile potential prefix weight
  simp only [add_sub_add_left_eq_sub]
  rw [← Finset.sum_sub_distrib]
  simp_rw [atom_potential_step t ht]
  rw [← Finset.sum_mul]
  rw [mul_div_cancel_right₀ _ hg]
  simp [Finset.sum_sub_distrib, Finset.mul_sum]

theorem recover_first {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) :
    mass A 0 = (weight A + slope t c A 0) / 2 := by
  rw [slope_formula t ht]
  have h : prefix A 0 = mass A 0 := by
    unfold prefix mass
    apply Finset.sum_congr rfl
    intro i _
    exact atom_prefix_zero (A i)
  rw [h]
  ring

theorem recover_internal {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (j : ℕ) :
    mass A (j + 1) = (slope t c A (j + 1) - slope t c A j) / 2 := by
  rw [slope_formula t ht, slope_formula t ht]
  have h : prefix A (j + 1) - prefix A j = mass A (j + 1) := by
    unfold prefix mass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact atom_prefix_step (A i) j
  linarith

theorem recover_last {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (n : ℕ) (hn : ∀ i, (A i).edge < n) :
    mass A n = (weight A - slope t c A (n - 1)) / 2 := by
  rw [slope_formula t ht]
  have h : prefix A (n - 1) = weight A - mass A n := by
    unfold prefix weight mass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact atom_prefix_end (A i) n (hn i)
  linarith

theorem atom_endpoint_sum (t : ℕ → ℝ) (ht : StrictMono t)
    (a : Atom) (n : ℕ) (hn : a.edge < n) :
    a.potential t 0 + a.potential t n = a.weight * (t n - t 0) := by
  have h00 : t 0 ≤ t a.edge := ht.monotone (by omega)
  have h01 : t 0 ≤ t (a.edge + 1) := ht.monotone (by omega)
  have h10 : t a.edge ≤ t n := ht.monotone (by omega)
  have h11 : t (a.edge + 1) ≤ t n := ht.monotone (by omega)
  unfold Atom.potential Atom.weight
  rw [abs_of_nonneg (sub_nonneg.mpr h00), abs_of_nonneg (sub_nonneg.mpr h01),
    abs_of_nonpos (sub_nonpos.mpr h10), abs_of_nonpos (sub_nonpos.mpr h11)]
  ring

theorem recover_stem {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (n : ℕ)
    (hn : ∀ i, (A i).edge < n) (hw : weight A = 1) :
    c = (profile t c A 0 + profile t c A n - (t n - t 0)) / 2 := by
  have h : potential t A 0 + potential t A n = t n - t 0 := by
    unfold potential
    rw [← Finset.sum_add_distrib]
    apply Eq.trans (Finset.sum_congr rfl (fun i _ => atom_endpoint_sum t ht (A i) n (hn i)))
    rw [← Finset.sum_mul]
    change weight A * (t n - t 0) = t n - t 0
    rw [hw, one_mul]
  unfold profile
  linarith

theorem potential_from_mass {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (A : ι → Atom)
    (n : ℕ) (hn : ∀ i, (A i).edge < n) (j : ℕ) :
    potential t A j = ∑ k ∈ Finset.range (n + 1), mass A k * |t k - t j| := by
  unfold potential mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold Atom.potential Atom.mass
  simp only [add_mul, Finset.sum_add_distrib]
  have hi : (A i).edge < n + 1 := by omega
  have hi1 : (A i).edge + 1 < n + 1 := by omega
  simp [hi, hi1]

theorem same_profile_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (t : ℕ → ℝ) (ht : StrictMono t)
    (n : ℕ) (hn : 0 < n) (c d : ℝ) (A : ι → Atom) (B : κ → Atom)
    (hA : ∀ i, (A i).edge < n) (hB : ∀ i, (B i).edge < n)
    (hwA : weight A = 1) (hwB : weight B = 1) :
    (∀ j ≤ n, profile t c A j = profile t d B j) ↔
      c = d ∧ ∀ j ≤ n, mass A j = mass B j := by
  constructor
  · intro h
    have hc : c = d := by
      rw [recover_stem t ht c A n hA hwA, recover_stem t ht d B n hB hwB]
      rw [h 0 (by omega), h n le_rfl]
    refine ⟨hc, ?_⟩
    intro j hj
    have hs : ∀ k < n, slope t c A k = slope t d B k := by
      intro k hk
      unfold slope
      rw [h (k + 1) (by omega), h k (by omega)]
    by_cases hj0 : j = 0
    · subst j
      rw [recover_first t ht, recover_first t ht, hwA, hwB, hs 0 hn]
    by_cases hjn : j = n
    · subst j
      rw [recover_last t ht c A n hA, recover_last t ht d B n hB,
        hwA, hwB, hs (n - 1) (by omega)]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [recover_internal t ht, recover_internal t ht,
        hs (k + 1) (by omega), hs k (by omega)]
  · rintro ⟨rfl, h⟩ j hj
    unfold profile
    rw [potential_from_mass t A n hA, potential_from_mass t B n hB]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k (by exact Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

end PathAttachment
