import PathAttachment.Runs

noncomputable section

namespace PathAttachment

def rawSlope (t f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (f (j + 1) - f j) / (t (j + 1) - t j)

def decode (n : ℕ) (t f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (1 + rawSlope t f 0) / 2
  else if j < n then (rawSlope t f j - rawSlope t f (j - 1)) / 2
  else if j = n then (1 - rawSlope t f (n - 1)) / 2 else 0

def decodedStem (n : ℕ) (t f : ℕ → ℝ) : ℝ :=
  (f 0 + f n - (t n - t 0)) / 2

theorem decoded_prefix (n : ℕ) (t f : ℕ → ℝ) (k : ℕ) (hk : k < n) :
    (∑ j ∈ Finset.range (k + 1), decode n t f j) = (1 + rawSlope t f k) / 2 := by
  induction k with
  | zero => simp [decode]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hk1 : k + 1 < n := by omega
    simp only [decode, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      if_pos hk1, Nat.add_sub_cancel]
    ring

theorem decoded_total (n : ℕ) (hn : 0 < n) (t f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), decode n t f j) = 1 := by
  rw [Finset.sum_range_succ]
  have hn1 : n - 1 + 1 = n := by omega
  have hp := decoded_prefix n t f (n - 1) (by omega)
  rw [hn1] at hp
  rw [hp]
  simp [decode, Nat.ne_of_gt hn]
  ring

theorem mass_total {ι : Type*} [Fintype ι] (n : ℕ) (A : ι → Atom)
    (hn : ∀ i, (A i).edge < n) :
    (∑ j ∈ Finset.range (n + 1), mass A j) = weight A := by
  unfold mass weight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold Atom.mass Atom.weight
  have hi : (A i).edge < n + 1 := by omega
  have hi1 : (A i).edge + 1 < n + 1 := by omega
  simp [Finset.sum_add_distrib, hi, hi1]

theorem recover_decode {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (hA : ∀ i, (A i).edge < n) (hw : weight A = 1) :
    ∀ j, mass A j = decode n t (profile t c A) j := by
  intro j
  by_cases hj0 : j = 0
  · subst j
    simpa [decode, rawSlope, slope, hw] using recover_first t ht c A
  by_cases hjn : j < n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    simpa [decode, rawSlope, slope, hjn] using recover_internal t ht c A k
  by_cases hje : j = n
  · subst j
    simpa [decode, rawSlope, slope, hw, hj0] using recover_last t ht c A n hA
  · have hz : mass A j = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro i _
      have hh := hA i
      have h0 : j ≠ (A i).edge := by omega
      have h1 : j ≠ (A i).edge + 1 := by omega
      simp [Atom.mass, h0, h1]
    simp [decode, hj0, hjn, hje, hz]

theorem reconstruct_profile {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t f : ℕ → ℝ) (ht : StrictMono t)
    (A : ι → Atom) (hA : ∀ i, (A i).edge < n)
    (hm : ∀ j, mass A j = decode n t f j) :
    weight A = 1 ∧ ∀ j ≤ n, profile t (decodedStem n t f) A j = f j := by
  have hw : weight A = 1 := by
    rw [← mass_total n A hA]
    simp_rw [hm]
    exact decoded_total n hn t f
  let c := decodedStem n t f
  have hs : ∀ j < n, slope t c A j = rawSlope t f j := by
    intro j hj
    induction j with
    | zero =>
      have hh := recover_first t ht c A
      rw [hm, hw] at hh
      simp only [decode, if_pos rfl] at hh
      linarith
    | succ j ih =>
      have hh := recover_internal t ht c A j
      rw [hm] at hh
      have hj1 : j + 1 < n := by omega
      simp only [decode, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        if_pos hj1, Nat.add_sub_cancel] at hh
      have hprev := ih (by omega)
      linarith
  have hd : ∀ j ≤ n,
      profile t c A j - f j = profile t c A 0 - f 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hprev := ih (by omega)
      have hh := hs j (by omega)
      unfold slope rawSlope at hh
      have hg : t (j + 1) - t j ≠ 0 := ne_of_gt (sub_pos.mpr (ht (by omega)))
      have he := (div_left_inj₀ hg).mp hh
      linarith
  have hend := recover_stem t ht c A n hA hw
  have hdn := hd n le_rfl
  have hc : profile t c A 0 = f 0 := by
    dsimp [c, decodedStem] at hend
    linarith
  refine ⟨hw, ?_⟩
  intro j hj
  have hh := hd j hj
  change profile t c A j = f j
  linarith

/-- Existence and the exact optimum for the observed profile, with the
observable positive runs supplied in their canonical interval representation. -/
theorem decoded_optimum {b n : ℕ} (hn : 0 < n) (t f : ℕ → ℝ)
    (ht : StrictMono t) (R : RunSystem b n (decode n t f))
    (hr : ∀ i, 2 ≤ R.length i) :
    Valid n (coverAtom (decode n t f) R.edges) ∧
    weight (coverAtom (decode n t f) R.edges) = 1 ∧
    (∀ j ≤ n, profile t (decodedStem n t f) (coverAtom (decode n t f) R.edges) j = f j) ∧
    Fintype.card R.edges = R.cost ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom) (c : ℝ),
      Valid n A → weight A = 1 →
      (∀ j ≤ n, profile t c A j = f j) → R.cost ≤ Fintype.card ι := by
  obtain ⟨hv, hm, hc, hlo⟩ := run_minimum_sites R hr
  have hrec := reconstruct_profile n hn t f ht (coverAtom (decode n t f) R.edges)
    (fun i => (hv i).2) hm
  refine ⟨hv, hrec.1, hrec.2, hc, ?_⟩
  intro ι _ A c hA hw hprof
  apply hlo ι A (fun i => (hA i).1)
  intro j
  have hd := recover_decode n hn t ht c A (fun i => (hA i).2) hw j
  rw [hd]
  unfold decode rawSlope
  split_ifs with h0 h1 h2
  · rw [hprof 1 (by omega), hprof 0 (by omega)]
  · rw [hprof (j + 1) (by omega), hprof j (by omega),
      hprof (j - 1 + 1) (by omega), hprof (j - 1) (by omega)]
  · rw [hprof (n - 1 + 1) (by omega), hprof (n - 1) (by omega)]
  · rfl

end PathAttachment
