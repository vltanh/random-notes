module

public import HybridCutoff.Defs

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace HybridCutoff

/-- A finite mixture with strictly positive route weights has the first route cutoff. -/
theorem route_cutoff {J : Type*} [Fintype J] (F : J → ℝ → ℝ) (weight age : J → ℝ)
    (j₀ : J) (hw : ∀ j, 0 < weight j) (hmin : ∀ j, age j₀ ≤ age j)
    (hbelow : ∀ j a, a < age j → F j a = 0)
    (habove : ∀ j a, age j < a → 0 < F j a)
    (hnonneg : ∀ j a, 0 ≤ F j a) :
    (∀ a < age j₀, ∑ j, weight j * F j a = 0) ∧
    (∀ a > age j₀, 0 < ∑ j, weight j * F j a) := by
  sorry

/-- The three extremum patterns orient an already ordered dated cycle. -/
theorem exact_decode {d : ℕ} (C : Cycle d) (hC : Valid C) :
    decode (cycleOrder C) (cutoff C) 0 = some (C.hybrid, C.rootSide) := by
  sorry

/-- Perturbing all cutoffs in a common error interval preserves the same pattern. -/
theorem tolerant_decode {d : ℕ} (C : Cycle d) (hC : Valid C)
    (est : Pair d → ℝ) (r ε ζ Δ : ℝ) (hr : 0 < r) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hg : SeparatedValues (fun e => r * cutoff C e) Δ) (hgap : 2*(ε+2*ζ) < Δ)
    (hest : ∀ e, r*cutoff C e - ζ ≤ est e ∧ est e ≤ r*cutoff C e + ε + ζ) :
    decode (cycleOrder C) est (ε+2*ζ) = some (C.hybrid, C.rootSide) := by
  sorry

/-- A common unknown positive rate multiplier preserves latent cutoff ratios in law. -/
theorem rate_ratio_identifiability {d : ℕ} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Ω → ℝ) (R' : Ω' → ℝ) (T : Pair d → Ω → ℝ) (T' : Pair d → Ω' → ℝ)
    (m m' : Pair d → ℝ)
    (hR : Measurable R) (hR' : Measurable R')
    (hposR : ∀ᵐ ω ∂μ, 0 < R ω) (hposR' : ∀ᵐ ω ∂ν, 0 < R' ω)
    (hT : ∀ e, Measurable (T e)) (hT' : ∀ e, Measurable (T' e))
    (hclock : ∀ e, IndepFun R (T e) μ) (hclock' : ∀ e, IndepFun R' (T' e) ν)
    (hm : ∀ e, 0 < m e ∧ LowerEndpoint μ (T e) (m e) ∧ HasExpMoment μ (T e))
    (hm' : ∀ e, 0 < m' e ∧ LowerEndpoint ν (T' e) (m' e) ∧ HasExpMoment ν (T' e))
    (hobs : ∀ e t, observedLogCF μ R (T e) t = observedLogCF ν R' (T' e) t) :
    ∀ e f, m e / m f = m' e / m' f := by
  sorry

/-- An ideal sample with enough near-onset entries protects the trimmed value. -/
theorem trimmed_bound {n : ℕ} (B : ℕ) (Y X : Fin n → ℝ)
    (corrupt : Finset (Fin n)) (v onset ε ζ : ℝ)
    (hB : corrupt.card ≤ B) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ)
    (hY : ∀ i, onset ≤ Y i)
    (hX : ∀ i ∉ corrupt, |X i - Y i| ≤ ζ)
    (hmany : 2*B+1 ≤ (Finset.univ.filter (fun i => Y i ≤ onset+ε)).card)
    (hv : IsTrimmedValue B X v) :
    onset - ζ ≤ v ∧ v ≤ onset + ε + ζ := by
  sorry

/-- Finite-locus recovery from independent ideal matrices with adversarial replacements. -/
theorem sample_bound {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (C : Cycle d) (hC : Valid C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y X : Fin n → Ω → Pair d → ℝ) (estimate : Ω → Pair d → ℝ)
    (B : ℕ) (hn : 2*B < n) (r ε ζ Δ : ℝ) (hr : 0 < r) (hε : 0 < ε) (hζ : 0 ≤ ζ)
    (hsep : SeparatedValues (fun e => r*cutoff C e) Δ) (hgap : 2*(ε+2*ζ) < Δ)
    (hY : ∀ k, Measurable (Y k)) (hind : iIndepFun Y μ)
    (hSupport : ∀ k e, LowerEndpoint μ (fun ω => Y k ω e) (r*cutoff C e))
    (p : Pair d → ℝ)
    (hp : ∀ k e, p e = (μ {ω | Y k ω e ≤ r*cutoff C e+ε}).toReal)
    (hX : ∀ ω, ∃ corrupt : Finset (Fin n), corrupt.card ≤ B ∧
      ∀ k ∉ corrupt, ∀ e, |X k ω e - Y k ω e| ≤ ζ)
    (hest : ∀ ω e, IsTrimmedValue B (fun k => X k ω e) (estimate ω e)) :
    (μ {ω | decode (cycleOrder C) (estimate ω) (ε+2*ζ) ≠ some (C.hybrid, C.rootSide)}).toReal
      ≤ ∑ e : Pair d, binomialTail n B (p e) := by
  sorry

end HybridCutoff
