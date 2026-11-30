import PathAttachment.NetworkLink
import PathAttachment.AtomLadder

noncomputable section

namespace PathAttachment

theorem normalized_law_nonempty {ι : Type*} [Fintype ι]
    (A : ι → Atom) (hw : weight A = 1) : Nonempty ι := by
  classical
  by_contra h
  letI : IsEmpty ι := ⟨fun i => h ⟨i⟩⟩
  simp [weight] at hw

theorem normalized_law_card_pos {ι : Type*} [Fintype ι]
    (A : ι → Atom) (hw : weight A = 1) : 0 < Fintype.card ι := by
  exact Fintype.card_pos_iff.mpr (normalized_law_nonempty A hw)

/-- Refine the actual optimal law, preserving normalization and its raw
profile while producing exactly the asserted number of distinct sites. -/
theorem refined_optimal_law {b n : ℕ} (hn : 0 < n) (t f : ℕ → ℝ)
    (ht : StrictMono t) (R : RunSystem b n (decode n t f))
    (hr : ∀ i, 2 ≤ R.length i) (i : R.edges) (m : ℕ) (hm : 0 < m) :
    let A := coverAtom (decode n t f) R.edges
    Valid n (refinedAtoms A i m) ∧
    weight (refinedAtoms A i m) = 1 ∧
    Function.Injective (fun j => (refinedAtoms A i m j).point t) ∧
    (∀ j ≤ n, profile t (decodedStem n t f) (refinedAtoms A i m) j = f j) ∧
    Fintype.card (RefinedIndex i m) = R.cost - 1 + m := by
  classical
  let A := coverAtom (decode n t f) R.edges
  obtain ⟨ha, hw, hp, hcard, hlo⟩ := decoded_optimum hn t f ht R hr
  have he : Function.Injective (fun j : R.edges => (A j).edge) := by
    intro j k hjk
    exact Subtype.ext hjk
  refine ⟨refined_valid n A ha i m hm, ?_,
    refined_sites_injective A (fun j => (ha j).1) he i m hm t ht, ?_, ?_⟩
  · rw [refined_weight n A ha i m hm]
    exact hw
  · intro j hj
    rw [refined_same_profile n t (decodedStem n t f) A ha i m hm]
    exact hp j hj
  · rw [refined_card, hcard]

/-- The decoder depends only on the observed finite knot range. -/
theorem decode_congr_on (n : ℕ) (hn : 0 < n) (t f g : ℕ → ℝ)
    (h : ∀ j ≤ n, f j = g j) : decode n t f = decode n t g := by
  funext j
  unfold decode rawSlope
  split_ifs with h0 h1 h2
  · rw [h 1 (by omega), h 0 (by omega)]
  · rw [h (j + 1) (by omega), h j (by omega),
      h (j - 1 + 1) (by omega), h (j - 1) (by omega)]
  · rw [h (n - 1 + 1) (by omega), h (n - 1) (by omega)]
  · rfl

theorem stem_congr_on (n : ℕ) (t f g : ℕ → ℝ)
    (h : ∀ j ≤ n, f j = g j) : decodedStem n t f = decodedStem n t g := by
  simp only [decodedStem, h 0 (Nat.zero_le n), h n le_rfl]

/-- Changing unobserved coordinates leaves the same concrete witness. -/
def NetworkWitness.reprofile {n r : ℕ} {t f : ℕ → ℝ}
    (W : NetworkWitness n t f r) (g : ℕ → ℝ)
    (h : ∀ j ≤ n, f j = g j) : NetworkWitness n t g r where
  size := W.size
  program := W.program
  role := W.role
  sink := W.sink
  sourceEdge := W.sourceEdge
  sourcePoint := W.sourcePoint
  valid := W.valid
  binary := W.binary
  source_role := W.source_role
  sink_role := W.sink_role
  unique_sink := W.unique_sink
  reticulations := W.reticulations
  source_bound := W.source_bound
  source_left := W.source_left
  source_right := W.source_right
  source_injective := W.source_injective
  observation := fun j hj => (W.observation j hj).trans (h j hj)

theorem network_realizes_congr_on {n r : ℕ} {t f g : ℕ → ℝ}
    (H : NetworkRealizes n t f r) (h : ∀ j ≤ n, f j = g j) :
    NetworkRealizes n t g r := by
  obtain ⟨W⟩ := H
  exact ⟨W.reprofile g h⟩

theorem network_witness_necessary {n r : ℕ} (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t) (W : NetworkWitness n t f r) :
    (∀ j, 0 ≤ decode n t f j) ∧ NoIsolated (decode n t f) ∧
      0 < decodedStem n t f := by
  have hv : ¬ dagSource W.program W.sink := by
    intro hs
    have hh := (W.source_role W.sink).mpr hs
    rw [W.sink_role] at hh
    cases hh
  have hobs : ∀ j ≤ n,
      networkProfile W.program W.sink t W.sourcePoint j = f j := W.observation
  have hd := decode_congr_on n hn t _ f hobs
  have hc := stem_congr_on n t _ f hobs
  have hh := network_profile_necessary_conditions W.program W.valid W.sink hv t ht
    n hn W.sourceEdge W.sourcePoint W.source_bound W.source_left W.source_right
  rw [hd, hc] at hh
  exact hh

/-- Complete raw-input feasibility for the literal finite binary network
class, with no interval-extraction hypothesis. -/
theorem network_feasibility_iff (n : ℕ) (hn : 0 < n) (t f : ℕ → ℝ)
    (ht : StrictMono t) :
    (∃ r, NetworkRealizes n t f r) ↔
      (∀ j, 0 ≤ decode n t f j) ∧ NoIsolated (decode n t f) ∧
        0 < decodedStem n t f := by
  classical
  constructor
  · rintro ⟨r, ⟨W⟩⟩
    exact network_witness_necessary hn t f ht W
  · rintro ⟨hp, hi, hc⟩
    let C := positiveEdges n (decode n t f)
    let A := coverAtom (decode n t f) C
    obtain ⟨ha, hw, hprof⟩ := raw_profile_realization n hn t f ht hp hi
    have hC := all_positive_edges_cover n (decode n t f) hp (decode_beyond n t f) hi
    have hinj := cover_sites_injective (decode n t f) C hC t ht
    have hnet := atom_ladder_realizes n t ht (decodedStem n t f) hc A ha hw hinj
    exact ⟨Fintype.card C - 1, network_realizes_congr_on hnet hprof⟩

theorem network_witness_minimum_lower {b n r : ℕ} (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (R : RunSystem b n (decode n t f)) (hr : ∀ i, 2 ≤ R.length i)
    (W : NetworkWitness n t f r) : R.cost - 1 ≤ r := by
  obtain ⟨ha, hw, hp⟩ := dag_attachment_law W.program W.valid W.sink t ht n
    W.sourceEdge W.sourcePoint W.source_bound W.source_left W.source_right
  have ho := decoded_optimum hn t f ht R hr
  have hsize : R.cost ≤ Fintype.card (dagRoute W.program W.sink).sites :=
    ho.2.2.2.2 _ (routeAtom W.program W.sink t W.sourceEdge W.sourcePoint)
      (dagRoute W.program W.sink).meanLength ha hw
      (fun j hj => (hp j).trans (W.observation j hj))
  have hgraph := graph_reticulation_lower_for_route W.program W.role W.source_role
    W.binary W.unique_sink W.sink
  simp only [Fintype.card_coe] at hsize
  rw [W.reticulations] at hgraph
  omega

/-- Every integer at or above the certificate minimum has a concrete
positive ranked binary witness with exactly that many reticulations. -/
theorem network_reticulation_spectrum {b n : ℕ} (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (R : RunSystem b n (decode n t f)) (hr : ∀ i, 2 ≤ R.length i)
    (hc : 0 < decodedStem n t f) (r : ℕ) :
    NetworkRealizes n t f r ↔ R.cost - 1 ≤ r := by
  classical
  constructor
  · intro H
    obtain ⟨W⟩ := H
    exact network_witness_minimum_lower hn t f ht R hr W
  · intro hmin
    let A := coverAtom (decode n t f) R.edges
    obtain ⟨ha, hw, hp, hcard, hlo⟩ := decoded_optimum hn t f ht R hr
    have hne : Nonempty R.edges := normalized_law_nonempty A hw
    let i : R.edges := Classical.choice hne
    have hK : 0 < R.cost := by
      rw [← hcard]
      exact normalized_law_card_pos A hw
    let m := r + 2 - R.cost
    have hm : 0 < m := by dsimp [m]; omega
    obtain ⟨hb, hbw, hbi, hbf, hbc⟩ := refined_optimal_law hn t f ht R hr i m hm
    have hnet := atom_ladder_realizes n t ht (decodedStem n t f) hc
      (refinedAtoms A i m) hb hbw hbi
    have hcount : Fintype.card (RefinedIndex i m) - 1 = r := by
      rw [hbc]
      dsimp [m]
      omega
    rw [hcount] at hnet
    exact network_realizes_congr_on hnet hbf

end PathAttachment
