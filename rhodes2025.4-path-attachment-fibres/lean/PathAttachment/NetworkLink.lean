import PathAttachment.Routing
import PathAttachment.Splitting
import PathAttachment.Dense

noncomputable section

namespace PathAttachment

/-- The observable profile is computed from the actual recursive network route. -/
def networkProfile {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (v : Fin N) (t : ℕ → ℝ) (z : Fin N → ℝ) : ℕ → ℝ :=
  fun j => (dagRoute P v).distance z (t j)

theorem network_profile_necessary_conditions {N : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (hP : ∀ v, (P v).Valid)
    (v : Fin N) (hv : ¬ dagSource P v) (t : ℕ → ℝ) (ht : StrictMono t)
    (n : ℕ) (hn : 0 < n) (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1)) :
    (∀ j, 0 ≤ decode n t (networkProfile P v t z) j) ∧
    NoIsolated (decode n t (networkProfile P v t z)) ∧
    0 < decodedStem n t (networkProfile P v t z) := by
  obtain ⟨ha, hw, hp⟩ := dag_attachment_law P hP v t ht n edge z hedge hleft hright
  have hf : profile t (dagRoute P v).meanLength (routeAtom P v t edge z) =
      networkProfile P v t z := funext hp
  have hh := raw_profile_necessity n hn t ht (dagRoute P v).meanLength
    (routeAtom P v t edge z) ha hw
  rw [hf] at hh
  refine ⟨hh.1, hh.2.1, ?_⟩
  rw [hh.2.2]
  exact dag_route_mean_pos P hP v hv

/-- A closed-form lower bound for the reticulation count of a literal finite
ranked binary graph, from the canonical positive runs of its observed profile. -/
theorem network_reticulation_minimum_lower {N b n : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (hP : ∀ v, (P v).Valid)
    (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v)
    (hdegree : BinaryDegrees (dagArc P) role) (hsink : roleCount role .sink = 1)
    (v : Fin N) (t : ℕ → ℝ) (ht : StrictMono t) (hn : 0 < n)
    (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1))
    (R : RunSystem b n (decode n t (networkProfile P v t z)))
    (hrun : ∀ i, 2 ≤ R.length i) :
    R.cost - 1 ≤ roleCount role .hybrid := by
  obtain ⟨ha, hw, hp⟩ := dag_attachment_law P hP v t ht n edge z hedge hleft hright
  have ho := decoded_optimum hn t (networkProfile P v t z) ht R hrun
  have hc : R.cost ≤ Fintype.card (dagRoute P v).sites :=
    ho.2.2.2.2 _ (routeAtom P v t edge z) (dagRoute P v).meanLength ha hw
      (fun j _ => hp j)
  have hg := graph_reticulation_lower_for_route P role hsource hdegree hsink v
  simp only [Fintype.card_coe] at hc
  omega

end PathAttachment
