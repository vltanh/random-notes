import PathAttachment.Decoder

noncomputable section

namespace PathAttachment

def NoIsolated (p : ℕ → ℝ) : Prop :=
  ∀ j, 0 < p j → (0 < j ∧ 0 < p (j - 1)) ∨ 0 < p (j + 1)

def positiveEdges (n : ℕ) (p : ℕ → ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun i => 0 < p i ∧ 0 < p (i + 1))

theorem all_positive_edges_cover (n : ℕ) (p : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hs : ∀ j, n < j → p j = 0)
    (hi : NoIsolated p) : Covers p (positiveEdges n p) := by
  refine ⟨hp, ?_, ?_⟩
  · intro i hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro j hj
    have hjn : j ≤ n := by
      by_contra h
      have hz := hs j (by omega)
      linarith
    rcases hi j hj with hleft | hright
    · right
      refine ⟨hleft.1, ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), hleft.2, ?_⟩
      have he : j - 1 + 1 = j := by omega
      simpa [he] using hj
    · left
      have hj1 : j + 1 ≤ n := by
        by_contra h
        have hz := hs (j + 1) (by omega)
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj, hright⟩

theorem decode_beyond (n : ℕ) (t f : ℕ → ℝ) (j : ℕ) (hj : n < j) :
    decode n t f j = 0 := by
  simp [decode, show j ≠ 0 by omega, show ¬ j < n by omega, show j ≠ n by omega]

/-- Raw-vector sufficiency, without assuming a run decomposition. -/
theorem raw_profile_realization (n : ℕ) (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (hp : ∀ j, 0 ≤ decode n t f j) (hi : NoIsolated (decode n t f)) :
    let C := positiveEdges n (decode n t f)
    Valid n (coverAtom (decode n t f) C) ∧
    weight (coverAtom (decode n t f) C) = 1 ∧
    ∀ j ≤ n, profile t (decodedStem n t f) (coverAtom (decode n t f) C) j = f j := by
  let C := positiveEdges n (decode n t f)
  have hc : Covers (decode n t f) C :=
    all_positive_edges_cover n (decode n t f) hp (decode_beyond n t f) hi
  have he : ∀ i : C, (coverAtom (decode n t f) C i).edge < n := by
    intro i
    exact Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
  have hv : Valid n (coverAtom (decode n t f) C) :=
    fun i => ⟨cover_atom_positive _ C hc i, he i⟩
  have hr := reconstruct_profile n hn t f ht (coverAtom (decode n t f) C) he
    (cover_mass _ C hc)
  exact ⟨hv, hr.1, hr.2⟩

/-- Every physical strict-interior law has nonnegative decoded masses and no
isolated positive mass. Together with `raw_profile_realization` this is the
exact raw-data feasibility criterion. -/
theorem raw_profile_necessity {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (ha : Valid n A) (hw : weight A = 1) :
    (∀ j, 0 ≤ decode n t (profile t c A) j) ∧
    NoIsolated (decode n t (profile t c A)) ∧
    decodedStem n t (profile t c A) = c := by
  have hm := recover_decode n hn t ht c A (fun i => (ha i).2) hw
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [← hm]
    exact mass_nonneg A (fun i => (ha i).1) j
  · intro j hj
    simp only [← hm] at hj ⊢
    exact no_isolated_mass A (fun i => (ha i).1) j hj
  · exact (recover_stem t ht c A n (fun i => (ha i).2) hw).symm

theorem distinct_edge_points (t : ℕ → ℝ) (ht : StrictMono t)
    (a b : Atom) (ha : a.Positive) (hb : b.Positive) (he : a.edge ≠ b.edge) :
    a.point t ≠ b.point t := by
  have hpa := atom_point_interior t ht a ha
  have hpb := atom_point_interior t ht b hb
  rcases lt_or_gt_of_ne he with hab | hab
  · have hmid : t (a.edge + 1) ≤ t b.edge := ht.monotone (by omega)
    linarith
  · have hmid : t (b.edge + 1) ≤ t a.edge := ht.monotone (by omega)
    linarith

theorem cover_sites_injective (p : ℕ → ℝ) (C : Finset ℕ) (hc : Covers p C)
    (t : ℕ → ℝ) (ht : StrictMono t) :
    Function.Injective (fun i : C => (coverAtom p C i).point t) := by
  intro i j hij
  apply Subtype.ext
  by_contra hne
  exact distinct_edge_points t ht _ _ (cover_atom_positive p C hc i)
    (cover_atom_positive p C hc j) hne hij

end PathAttachment
