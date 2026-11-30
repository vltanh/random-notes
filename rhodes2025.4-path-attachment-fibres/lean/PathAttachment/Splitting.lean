import PathAttachment.Feasibility

noncomputable section

namespace PathAttachment

def centeredIndex (m : ℕ) (i : Fin m) : ℝ := 2 * (i.val : ℝ) + 1 - (m : ℝ)

theorem centered_sum (m : ℕ) : (∑ i : Fin m, centeredIndex m i) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hterm (i : Fin m) :
        centeredIndex (m + 1) i.castSucc = centeredIndex m i - 1 := by
      simp [centeredIndex, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ih]
    simp [centeredIndex]
    ring

def splitEpsilon (a : Atom) (m : ℕ) : ℝ := min a.left a.right / ((m : ℝ) + 1)

def splitAtom (a : Atom) (m : ℕ) (i : Fin m) : Atom where
  edge := a.edge
  left := (a.left + splitEpsilon a m * centeredIndex m i) / (m : ℝ)
  right := (a.right - splitEpsilon a m * centeredIndex m i) / (m : ℝ)

theorem split_atom_positive (a : Atom) (ha : a.Positive) (m : ℕ) (hm : 0 < m)
    (i : Fin m) : (splitAtom a m i).Positive := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hiR : (i.val : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hmin : 0 < min a.left a.right := lt_min ha.1 ha.2
  have he : 0 < splitEpsilon a m := div_pos hmin (by linarith)
  have heq : splitEpsilon a m * ((m : ℝ) + 1) = min a.left a.right := by
    unfold splitEpsilon
    field_simp [ne_of_gt (by linarith : 0 < (m : ℝ) + 1)]
  have hleft := min_le_left a.left a.right
  have hright := min_le_right a.left a.right
  constructor
  · apply div_pos _ hmR
    dsimp [centeredIndex]
    nlinarith [mul_nonneg (le_of_lt he) hi0]
  · apply div_pos _ hmR
    dsimp [centeredIndex]
    nlinarith [mul_pos he (sub_pos.mpr hiR)]

theorem split_left_sum (a : Atom) (m : ℕ) (hm : 0 < m) :
    (∑ i : Fin m, (splitAtom a m i).left) = a.left := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [splitAtom, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [centered_sum]
  simp [hm0]

theorem split_right_sum (a : Atom) (m : ℕ) (hm : 0 < m) :
    (∑ i : Fin m, (splitAtom a m i).right) = a.right := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [splitAtom, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [centered_sum]
  simp [hm0]

theorem split_mass (a : Atom) (m : ℕ) (hm : 0 < m) (j : ℕ) :
    mass (splitAtom a m) j = a.mass j := by
  unfold mass Atom.mass
  change (∑ i : Fin m, ((if j = a.edge then (splitAtom a m i).left else 0) +
    (if j = a.edge + 1 then (splitAtom a m i).right else 0))) =
      (if j = a.edge then a.left else 0) + (if j = a.edge + 1 then a.right else 0)
  rw [Finset.sum_add_distrib]
  by_cases h0 : j = a.edge <;> by_cases h1 : j = a.edge + 1 <;>
    simp [h0, h1, split_left_sum a m hm, split_right_sum a m hm]

theorem split_weight (a : Atom) (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (splitAtom a m i).weight = a.weight / (m : ℝ) := by
  simp only [Atom.weight, splitAtom]
  ring

theorem split_sites_injective (t : ℕ → ℝ) (ht : StrictMono t)
    (a : Atom) (ha : a.Positive) (m : ℕ) (hm : 0 < m) :
    Function.Injective (fun i : Fin m => (splitAtom a m i).point t) := by
  intro i j hij
  have hw : 0 < a.weight := add_pos ha.1 ha.2
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : 0 < splitEpsilon a m :=
    div_pos (lt_min ha.1 ha.2) (by linarith)
  have hg : t a.edge < t (a.edge + 1) := ht (by omega)
  unfold Atom.point at hij
  rw [split_weight a m hm i, split_weight a m hm j] at hij
  have hwnz : a.weight / (m : ℝ) ≠ 0 := ne_of_gt (div_pos hw hmR)
  have hnum := (div_left_inj₀ hwnz).mp hij
  dsimp [splitAtom, centeredIndex] at hnum
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmR
  field_simp [hm0] at hnum
  have hprod : (2 * splitEpsilon a m * (t a.edge - t (a.edge + 1))) *
      ((i.val : ℝ) - (j.val : ℝ)) = 0 := by nlinarith [hnum]
  have hcoef : 2 * splitEpsilon a m * (t a.edge - t (a.edge + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt he)) (sub_ne_zero.mpr (ne_of_lt hg))
  have hh : (i.val : ℝ) = (j.val : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hcoef)
  apply Fin.ext
  exact_mod_cast hh

def RefinedIndex {ι : Type*} (i : ι) (m : ℕ) := {j : ι // j ≠ i} ⊕ Fin m

def refinedAtoms {ι : Type*} (A : ι → Atom) (i : ι) (m : ℕ) :
    RefinedIndex i m → Atom := Sum.elim (fun j => A j.val) (splitAtom (A i) m)

theorem refined_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Atom) (i : ι) (m : ℕ) (hm : 0 < m) (j : ℕ) :
    mass (refinedAtoms A i m) j = mass A j := by
  unfold mass refinedAtoms
  rw [Fintype.sum_sum_type]
  change (∑ a : {a : ι // a ≠ i}, (A a.val).mass j) + mass (splitAtom (A i) m) j = _
  rw [split_mass (A i) m hm j]
  simpa [mass, add_comm] using (Fintype.sum_eq_add_sum_subtype_ne (fun a => (A a).mass j) i).symm

theorem refined_card {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (m : ℕ) :
    Fintype.card (RefinedIndex i m) = Fintype.card ι - 1 + m := by
  simp [RefinedIndex, Fintype.card_subtype_compl]

theorem refined_valid {ι : Type*} [Fintype ι]
    (n : ℕ) (A : ι → Atom) (hA : Valid n A) (i : ι) (m : ℕ) (hm : 0 < m) :
    Valid n (refinedAtoms A i m) := by
  intro j
  cases j with
  | inl j => exact hA j.val
  | inr j => exact ⟨split_atom_positive (A i) (hA i).1 m hm j, (hA i).2⟩

theorem refined_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (A : ι → Atom) (hA : Valid n A) (i : ι) (m : ℕ) (hm : 0 < m) :
    weight (refinedAtoms A i m) = weight A := by
  have hv := refined_valid n A hA i m hm
  rw [← mass_total n (refinedAtoms A i m) (fun a => (hv a).2),
    ← mass_total n A (fun a => (hA a).2)]
  simp_rw [refined_mass A i m hm]

theorem refined_sites_injective {ι : Type*} (A : ι → Atom)
    (hA : ∀ j, (A j).Positive) (he : Function.Injective (fun j => (A j).edge))
    (i : ι) (m : ℕ) (hm : 0 < m) (t : ℕ → ℝ) (ht : StrictMono t) :
    Function.Injective (fun j : RefinedIndex i m => (refinedAtoms A i m j).point t) := by
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      congr 1
      apply Subtype.ext
      by_contra hne
      have hene : (A a.val).edge ≠ (A b.val).edge := fun h => hne (he h)
      exact distinct_edge_points t ht _ _ (hA a.val) (hA b.val) hene hab
    | inr b =>
      exfalso
      have hene : (A a.val).edge ≠ (A i).edge := fun h => a.property (he h)
      exact distinct_edge_points t ht _ _ (hA a.val) (split_atom_positive (A i) (hA i) m hm b) hene hab
  | inr a =>
    cases b with
    | inl b =>
      exfalso
      have hene : (A i).edge ≠ (A b.val).edge := fun h => b.property (he h).symm
      exact distinct_edge_points t ht _ _ (split_atom_positive (A i) (hA i) m hm a) (hA b.val) hene hab
    | inr b =>
      congr 1
      exact split_sites_injective t ht (A i) (hA i) m hm hab

theorem refined_same_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (t : ℕ → ℝ) (c : ℝ) (A : ι → Atom)
    (hA : Valid n A) (i : ι) (m : ℕ) (hm : 0 < m) :
    ∀ j, profile t c (refinedAtoms A i m) j = profile t c A j := by
  intro j
  unfold profile
  have hv := refined_valid n A hA i m hm
  rw [potential_from_mass t _ n (fun a => (hv a).2),
    potential_from_mass t A n (fun a => (hA a).2)]
  simp_rw [refined_mass A i m hm]

end PathAttachment
