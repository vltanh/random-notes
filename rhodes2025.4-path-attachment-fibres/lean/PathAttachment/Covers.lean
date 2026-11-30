import PathAttachment.Fibres

noncomputable section

namespace PathAttachment

theorem atom_mass_nonneg (a : Atom) (ha : a.Positive) (j : ℕ) : 0 ≤ a.mass j := by
  unfold Atom.mass
  split_ifs <;> linarith [ha.1, ha.2]

theorem atom_mass_pos_iff (a : Atom) (ha : a.Positive) (j : ℕ) :
    0 < a.mass j ↔ Incident a j := by
  unfold Atom.mass Incident
  split_ifs <;> simp_all [Atom.Positive] <;> linarith [ha.1, ha.2]

theorem mass_nonneg {ι : Type*} [Fintype ι] (A : ι → Atom)
    (ha : ∀ i, (A i).Positive) (j : ℕ) : 0 ≤ mass A j := by
  exact Finset.sum_nonneg (fun i _ => atom_mass_nonneg (A i) (ha i) j)

theorem positive_mass_iff {ι : Type*} [Fintype ι] (A : ι → Atom)
    (ha : ∀ i, (A i).Positive) (j : ℕ) :
    0 < mass A j ↔ ∃ i, Incident (A i) j := by
  unfold mass
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => atom_mass_nonneg (A i) (ha i) j)]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr (fun i => atom_mass_pos_iff (A i) (ha i) j)

theorem no_isolated_mass {ι : Type*} [Fintype ι] (A : ι → Atom)
    (ha : ∀ i, (A i).Positive) (j : ℕ) (hj : 0 < mass A j) :
    (0 < j ∧ 0 < mass A (j - 1)) ∨ 0 < mass A (j + 1) := by
  obtain ⟨i, hi⟩ := (positive_mass_iff A ha j).mp hj
  rcases hi with rfl | hi
  · right
    exact (positive_mass_iff A ha _).mpr ⟨i, Or.inr rfl⟩
  · left
    refine ⟨by omega, ?_⟩
    apply (positive_mass_iff A ha _).mpr
    refine ⟨i, Or.inl ?_⟩
    omega

theorem separated_lower_bound {ι : Type*} [Fintype ι] (A : ι → Atom)
    (ha : ∀ i, (A i).Positive) (W : Finset ℕ) (hW : Separated W)
    (hp : ∀ j ∈ W, 0 < mass A j) : W.card ≤ Fintype.card ι := by
  classical
  have he : ∀ j : W, ∃ i, Incident (A i) j.val := by
    intro j
    exact (positive_mass_iff A ha j.val).mp (hp j.val j.property)
  choose f hf using he
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hne
    have hsep := hW a.val a.property b.val b.property hne
    have hfa := hf a
    have hfb := hf b
    rw [← hab] at hfb
    unfold Incident at hfa hfb
    rcases hfa with hfa | hfa <;> rcases hfb with hfb | hfb <;>
      rcases hsep with hsep | hsep <;> omega
  simpa using Fintype.card_le_of_injective f hinj

/-- A finite set of path edges, with strict positivity at both endpoints. -/
def Covers (p : ℕ → ℝ) (C : Finset ℕ) : Prop :=
  (∀ j, 0 ≤ p j) ∧
  (∀ i ∈ C, 0 < p i ∧ 0 < p (i + 1)) ∧
  (∀ j, 0 < p j → j ∈ C ∨ (0 < j ∧ j - 1 ∈ C))

def incidence (C : Finset ℕ) (j : ℕ) : ℝ :=
  (if j ∈ C then 1 else 0) + (if 0 < j ∧ j - 1 ∈ C then 1 else 0)

def coverAtom (p : ℕ → ℝ) (C : Finset ℕ) (i : C) : Atom where
  edge := i.val
  left := p i.val / incidence C i.val
  right := p (i.val + 1) / incidence C (i.val + 1)

theorem incidence_pos_of_positive (p : ℕ → ℝ) (C : Finset ℕ)
    (h : Covers p C) (j : ℕ) (hj : 0 < p j) : 0 < incidence C j := by
  obtain hc | hc := h.2.2 j hj
  · simp only [incidence, if_pos hc]
    split_ifs <;> norm_num
  · simp only [incidence, if_pos hc]
    split_ifs <;> norm_num

theorem cover_atom_positive (p : ℕ → ℝ) (C : Finset ℕ)
    (h : Covers p C) (i : C) : (coverAtom p C i).Positive := by
  obtain ⟨hl, hr⟩ := h.2.1 i.val i.property
  exact ⟨div_pos hl (incidence_pos_of_positive p C h _ hl),
    div_pos hr (incidence_pos_of_positive p C h _ hr)⟩

theorem cover_mass (p : ℕ → ℝ) (C : Finset ℕ) (h : Covers p C) (j : ℕ) :
    mass (coverAtom p C) j = p j := by
  classical
  unfold mass coverAtom Atom.mass
  simp only [Finset.sum_add_distrib]
  have hleft : (∑ i : C, if j = i.val then p i.val / incidence C i.val else 0) =
      if j ∈ C then p j / incidence C j else 0 := by
    by_cases hj : j ∈ C
    · let v : C := ⟨j, hj⟩
      rw [if_pos hj]
      rw [show p j / incidence C j =
        (if j = v.val then p v.val / incidence C v.val else 0) by simp [v]]
      apply Finset.sum_eq_single v
      · intro b _ hb
        have hne : j ≠ b.val := by
          intro heq
          apply hb
          apply Subtype.ext
          exact heq.symm
        simp [hne]
      · simp
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i _
      have hne : j ≠ i.val := by
        intro heq
        exact hj (heq ▸ i.property)
      simp [hne]
  have hright : (∑ i : C, if j = i.val + 1 then
        p (i.val + 1) / incidence C (i.val + 1) else 0) =
      if 0 < j ∧ j - 1 ∈ C then p j / incidence C j else 0 := by
    by_cases hj : 0 < j ∧ j - 1 ∈ C
    · let v : C := ⟨j - 1, hj.2⟩
      rw [if_pos hj]
      have hv : j = v.val + 1 := by dsimp [v]; omega
      rw [show p j / incidence C j =
        (if j = v.val + 1 then p (v.val + 1) / incidence C (v.val + 1) else 0) by simp [hv]]
      apply Finset.sum_eq_single v
      · intro b _ hb
        have hne : j ≠ b.val + 1 := by
          intro heq
          apply hb
          apply Subtype.ext
          dsimp [v]
          omega
        simp [hne]
      · simp
    · rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro i _
      have hne : j ≠ i.val + 1 := by
        intro heq
        apply hj
        refine ⟨by omega, ?_⟩
        have : j - 1 = i.val := by omega
        simpa [this] using i.property
      simp [hne]
  rw [hleft, hright]
  by_cases hp : 0 < p j
  · have hd := incidence_pos_of_positive p C h j hp
    unfold incidence at *
    split_ifs at * <;> norm_num at * <;> linarith
  · have hz : p j = 0 := le_antisymm (le_of_not_gt hp) (h.1 j)
    simp [hz]

/-- A concrete primal-dual certificate establishes the exact smallest number
of strict attachment sites in a distance-equivalence fibre. -/
theorem certified_minimum (p : ℕ → ℝ) (C W : Finset ℕ)
    (hC : Covers p C) (hW : Separated W) (hp : ∀ j ∈ W, 0 < p j)
    (hcard : W.card = C.card) :
    (∀ i : C, (coverAtom p C i).Positive) ∧
    (∀ j, mass (coverAtom p C) j = p j) ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom),
      (∀ i, (A i).Positive) → (∀ j, mass A j = p j) → C.card ≤ Fintype.card ι := by
  refine ⟨cover_atom_positive p C hC, cover_mass p C hC, ?_⟩
  intro ι _ A ha hm
  rw [← hcard]
  apply separated_lower_bound A ha W hW
  intro j hj
  rw [hm]
  exact hp j hj

end PathAttachment
