import PathAttachment.LadderRouting

noncomputable section

namespace PathAttachment

/-- A concrete finite ranked binary network realizing an observed corrected
profile. Source positions are distinct strict subdivisions of backbone gaps. -/
structure NetworkWitness (n : ℕ) (t f : ℕ → ℝ) (r : ℕ) where
  size : ℕ
  program : ∀ v : Fin size, RankedStep v
  role : Fin size → VertexRole
  sink : Fin size
  sourceEdge : Fin size → ℕ
  sourcePoint : Fin size → ℝ
  valid : ∀ v, (program v).Valid
  binary : BinaryDegrees (dagArc program) role
  source_role : ∀ v, role v = .source ↔ dagSource program v
  sink_role : role sink = .sink
  unique_sink : roleCount role .sink = 1
  reticulations : roleCount role .hybrid = r
  source_bound : ∀ v, dagSource program v → sourceEdge v < n
  source_left : ∀ v, dagSource program v → t (sourceEdge v) < sourcePoint v
  source_right : ∀ v, dagSource program v → sourcePoint v < t (sourceEdge v + 1)
  source_injective : ∀ u v, dagSource program u → dagSource program v →
    sourcePoint u = sourcePoint v → u = v
  observation : ∀ j ≤ n, (dagRoute program sink).distance sourcePoint (t j) = f j

def NetworkRealizes (n : ℕ) (t f : ℕ → ℝ) (r : ℕ) : Prop :=
  Nonempty (NetworkWitness n t f r)

theorem fin_atoms_ladder_realizes {k : ℕ} (hk : 0 < k)
    (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (c : ℝ) (hc : 0 < c)
    (A : Fin k → Atom) (hA : Valid n A) (hweight : weight A = 1)
    (hinj : Function.Injective (fun i => (A i).point t)) :
    NetworkRealizes n t (profile t c A) (k - 1) := by
  classical
  let w : ℕ → ℝ := fun i => if hi : i < k then (A ⟨i, hi⟩).weight else 0
  let P := ladderProgram k hk w c
  let sink := ladderSink k hk
  let edge : Fin (2 * k) → ℕ := fun i =>
    if hi : i.val < k then (A ⟨i.val, hi⟩).edge else 0
  let z : Fin (2 * k) → ℝ := fun i =>
    if hi : i.val < k then (A ⟨i.val, hi⟩).point t else 0
  have hw : ∀ i < k, 0 < w i := by
    intro i hi
    simp only [w, dif_pos hi]
    exact add_pos (hA ⟨i, hi⟩).1.1 (hA ⟨i, hi⟩).1.2
  have htotal : routePrefix w k = 1 := by
    unfold routePrefix
    rw [← Fin.sum_univ_eq_sum_range]
    have heq : (∑ i : Fin k, w i.val) = weight A := by
      unfold weight
      apply Finset.sum_congr rfl
      intro i _
      simp [w, i.isLt]
    rw [heq, hweight]
  have hsrc (s : Fin (2 * k)) : dagSource P s ↔ s.val < k := by
    dsimp [P]
    rw [← ladder_program_source]
    unfold ladderRole
    split_ifs <;> simp_all
  have hvalid := ladder_program_valid k hk w c hw hc
  have hmean : (dagRoute P sink).meanLength = c := by
    rw [ladder_program_mean]
    exact ladderHeight_sink k hk c
  have hmass (s : Fin (2 * k)) : (dagRoute P sink).mass s =
      if s.val < k then w s.val else 0 := by
    rw [ladder_program_mass k hk w c hw]
    have hs₀ : ¬ sink.val < k := by dsimp [sink, ladderSink]; omega
    have hs₁ : ¬ sink.val + 1 < 2 * k := by dsimp [sink, ladderSink]; omega
    simp [ladderDistribution, hs₀, hs₁, prefixDistribution, htotal]
  have hobs (j : ℕ) : (dagRoute P sink).distance z (t j) = profile t c A j := by
    let emb : Fin k → Fin (2 * k) := fun i => ⟨i.val, by have := i.isLt; omega⟩
    have hemb : Function.Injective emb := by
      intro i l h
      apply Fin.ext
      exact congrArg Fin.val h
    let G : Fin (2 * k) → ℝ := fun s =>
      (if s.val < k then w s.val else 0) * |z s - t j|
    have hsum : (∑ i : Fin k, (A i).weight * |(A i).point t - t j|) = ∑ s, G s := by
      apply Fintype.sum_of_injective emb hemb
      · intro s hs
        have hnot : ¬ s.val < k := by
          intro hlt
          apply hs
          refine ⟨⟨s.val, hlt⟩, ?_⟩
          apply Fin.ext
          rfl
        simp [G, hnot]
      · intro i
        simp [G, emb, z, w, i.isLt]
    rw [route_distance_formula, hmean]
    simp_rw [hmass]
    change c + ∑ s, G s = profile t c A j
    rw [← hsum]
    unfold profile potential
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact atom_physical_distance t ht (A i) (hA i).1 j
  refine ⟨{
    size := 2 * k
    program := P
    role := ladderRole k
    sink := sink
    sourceEdge := edge
    sourcePoint := z
    valid := hvalid
    binary := ladder_program_binary k hk w c
    source_role := ladder_program_source k hk w c
    sink_role := ?_
    unique_sink := ladder_sink_count k hk
    reticulations := ladder_reticulation_count k hk
    source_bound := ?_
    source_left := ?_
    source_right := ?_
    source_injective := ?_
    observation := fun j _ => hobs j
  }⟩
  · have hs₀ : ¬ sink.val < k := by dsimp [sink, ladderSink]; omega
    have hs₁ : ¬ sink.val + 1 < 2 * k := by dsimp [sink, ladderSink]; omega
    simp [ladderRole, hs₀, hs₁]
  · intro s hs
    have hlt := (hsrc s).mp hs
    simpa [edge, hlt] using (hA ⟨s.val, hlt⟩).2
  · intro s hs
    have hlt := (hsrc s).mp hs
    simpa [edge, z, hlt] using (atom_point_interior t ht (A ⟨s.val, hlt⟩) (hA _).1).1
  · intro s hs
    have hlt := (hsrc s).mp hs
    simpa [edge, z, hlt] using (atom_point_interior t ht (A ⟨s.val, hlt⟩) (hA _).1).2
  · intro s u hs hu hzu
    have hslt := (hsrc s).mp hs
    have hult := (hsrc u).mp hu
    have hpoints : (A ⟨s.val, hslt⟩).point t = (A ⟨u.val, hult⟩).point t := by
      simpa [z, hslt, hult] using hzu
    have heq := hinj hpoints
    exact Fin.ext (congrArg Fin.val heq)

/-- Every positive finite physical atom law has a concrete binary ranked
network realization with exactly one fewer reticulation than source sites. -/
theorem atom_ladder_realizes {ι : Type*} [Fintype ι]
    (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (c : ℝ) (hc : 0 < c)
    (A : ι → Atom) (hA : Valid n A) (hweight : weight A = 1)
    (hinj : Function.Injective (fun i => (A i).point t)) :
    NetworkRealizes n t (profile t c A) (Fintype.card ι - 1) := by
  classical
  have hk : 0 < Fintype.card ι := by
    by_contra h
    have hzero : Fintype.card ι = 0 := by omega
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
    have hz : weight A = 0 := by simp [weight]
    linarith
  let E := Fintype.equivFin ι
  let B : Fin (Fintype.card ι) → Atom := fun i => A (E.symm i)
  have hB : Valid n B := fun i => hA (E.symm i)
  have hBw : weight B = 1 := by
    change (∑ i : Fin (Fintype.card ι), (A (E.symm i)).weight) = 1
    rw [E.symm.sum_comp]
    exact hweight
  have hBi : Function.Injective (fun i => (B i).point t) := by
    intro i j hij
    apply E.symm.injective
    exact hinj hij
  have hprofile : profile t c B = profile t c A := by
    funext j
    change c + (∑ i : Fin (Fintype.card ι), (A (E.symm i)).potential t j) =
      c + ∑ i : ι, (A i).potential t j
    rw [E.symm.sum_comp]
  have hr := fin_atoms_ladder_realizes hk n t ht c hc B hB hBw hBi
  rw [hprofile] at hr
  exact hr

end PathAttachment

end
