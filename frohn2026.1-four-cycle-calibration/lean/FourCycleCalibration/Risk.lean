import FourCycleCalibration.Repair

set_option autoImplicit false

namespace FourCycleCalibration

theorem finite_six_event_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) (F : Pair → Ω → Prop)
    (hcover : ∀ ω, E ω → ∃ i, F i ω) :
    finiteRisk μ E ≤ ∑ i : Pair, finiteRisk μ (F i) := by
  classical
  unfold finiteRisk
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω hω
  have hn : ∀ i ∈ (Finset.univ : Finset Pair),
      0 ≤ (if F i ω then μ ω else 0) := by
    intro i hi
    split_ifs <;> simp_all
  by_cases hE : E ω
  · obtain ⟨i,hi⟩ := hcover ω hE
    have h := Finset.single_le_sum hn (Finset.mem_univ i)
    simpa only [if_pos hE,if_pos hi] using h
  · simp only [if_neg hE]
    exact Finset.sum_nonneg hn

/-- The six Hoeffding inequalities are explicit external premises, not hidden axioms. -/
theorem concentration_transfer {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (observed : Ω → Pair → ℝ) (population : Pair → ℝ)
    (Failure : Ω → Prop) (k η : ℝ)
    (hgood : ∀ ω, (∀ i, |observed ω i-population i| ≤ η) → ¬Failure ω)
    (hHoeffding : ∀ i : Pair,
      finiteRisk μ (fun ω => η < |observed ω i-population i|) ≤
        2*Real.exp (-2*k*η^2)) :
    finiteRisk μ Failure ≤ 12*Real.exp (-2*k*η^2) := by
  classical
  have hcover : ∀ ω, Failure ω → ∃ i : Pair,
      η < |observed ω i-population i| := by
    intro ω hf
    by_contra hno
    push_neg at hno
    exact hgood ω hno hf
  calc
    finiteRisk μ Failure ≤ ∑ i : Pair,
        finiteRisk μ (fun ω => η < |observed ω i-population i|) :=
      finite_six_event_bound μ hμ Failure _ hcover
    _ ≤ ∑ i : Pair, 2*Real.exp (-2*k*η^2) :=
      Finset.sum_le_sum (fun i hi => hHoeffding i)
    _ = 12*Real.exp (-2*k*η^2) := by norm_num [Fin.sum_univ_succ] <;> ring

end FourCycleCalibration
