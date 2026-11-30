import PathAttachment.Fibres

noncomputable section

namespace PathAttachment

/-- Inverse barycentric transfer of an arbitrary positive physical attachment. -/
def physicalAtom (t : ℕ → ℝ) (e : ℕ) (w z : ℝ) : Atom where
  edge := e
  left := w * (t (e + 1) - z) / (t (e + 1) - t e)
  right := w * (z - t e) / (t (e + 1) - t e)

theorem physicalAtom_spec (t : ℕ → ℝ) (e : ℕ) (w z : ℝ)
    (hw : 0 < w) (hz₀ : t e < z) (hz₁ : z < t (e + 1)) :
    (physicalAtom t e w z).Positive ∧
      (physicalAtom t e w z).weight = w ∧
      (physicalAtom t e w z).point t = z := by
  have hd : 0 < t (e + 1) - t e := by linarith
  have hdn : t (e + 1) - t e ≠ 0 := ne_of_gt hd
  have hp : (physicalAtom t e w z).Positive := by
    constructor
    · exact div_pos (mul_pos hw (sub_pos.mpr hz₁)) hd
    · exact div_pos (mul_pos hw (sub_pos.mpr hz₀)) hd
  have hweight : (physicalAtom t e w z).weight = w := by
    unfold physicalAtom Atom.weight
    field_simp [hdn]
    ring
  refine ⟨hp, hweight, ?_⟩
  unfold Atom.point
  rw [hweight]
  change ((w * (t (e + 1) - z) / (t (e + 1) - t e)) * t e +
      (w * (z - t e) / (t (e + 1) - t e)) * t (e + 1)) / w = z
  field_simp [hdn, ne_of_gt hw]
  ring

theorem physical_law_weight {ι : Type*} [Fintype ι]
    (t : ℕ → ℝ) (e : ι → ℕ) (w z : ι → ℝ)
    (hw : ∀ i, 0 < w i)
    (hz₀ : ∀ i, t (e i) < z i) (hz₁ : ∀ i, z i < t (e i + 1)) :
    weight (fun i => physicalAtom t (e i) (w i) (z i)) = ∑ i, w i := by
  unfold weight
  apply Finset.sum_congr rfl
  intro i _
  exact (physicalAtom_spec t (e i) (w i) (z i) (hw i) (hz₀ i) (hz₁ i)).2.1

theorem physical_law_profile {ι : Type*} [Fintype ι]
    (t : ℕ → ℝ) (ht : StrictMono t) (e : ι → ℕ) (w z : ι → ℝ)
    (hw : ∀ i, 0 < w i)
    (hz₀ : ∀ i, t (e i) < z i) (hz₁ : ∀ i, z i < t (e i + 1))
    (c : ℝ) (j : ℕ) :
    profile t c (fun i => physicalAtom t (e i) (w i) (z i)) j =
      c + ∑ i, w i * |z i - t j| := by
  unfold profile potential
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hs := physicalAtom_spec t (e i) (w i) (z i) (hw i) (hz₀ i) (hz₁ i)
  rw [← atom_physical_distance t ht _ hs.1, hs.2.1, hs.2.2]

theorem physical_points_injective {ι : Type*}
    (t : ℕ → ℝ) (ht : StrictMono t) (A : ι → Atom)
    (hp : ∀ i, (A i).Positive)
    (he : Function.Injective (fun i => (A i).edge)) :
    Function.Injective (fun i => (A i).point t) := by
  intro i j h
  apply he
  have hi := atom_point_interior t ht (A i) (hp i)
  have hj := atom_point_interior t ht (A j) (hp j)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have htij := ht.monotone (show (A i).edge + 1 ≤ (A j).edge by omega)
    linarith
  · have htji := ht.monotone (show (A j).edge + 1 ≤ (A i).edge by omega)
    linarith

end PathAttachment

end
