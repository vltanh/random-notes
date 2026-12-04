import Mathlib

/-!
# Failure exponents for three-taxon summaries without a substitution clock

The-Anh Vu-Le directed the work with OpenAI Codex assistance.
The probability and asymptotic claims are presented as draft statements.
-/

namespace NonclockTriples

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

abbrev Taxon := Fin 3

def rootDepth (β : Taxon → ℝ) (F : ℝ → ℝ) (s : ℝ) (i : Taxon) : ℝ :=
  β i + F s

def distance (β : Taxon → ℝ) (F : ℝ → ℝ) (t : ℝ) (i j : Taxon) : ℝ :=
  β i + β j + 2 * F t

def corrected (H : Taxon → ℝ) (d : Taxon → Taxon → ℝ) (x i j : Taxon) : ℝ :=
  H x + (d i j - H i - H j) / 2

/-- Equation (1), rooted Farris correction removes unknown pendant offsets. -/
theorem rooted_correction_exact (β : Taxon → ℝ) (F : ℝ → ℝ)
    (T : Taxon → Taxon → ℝ) (s : ℝ) (x i j : Taxon) :
    corrected (rootDepth β F s) (fun p q => distance β F (T p q) p q) x i j =
      β x + F (T i j) := by
  sorry

/-- Proposition 1, one nonzero species-height contrast cancels an arbitrary locus scale. -/
theorem common_scale_removed (β : Taxon → ℝ) (F : ℝ → ℝ)
    (T : Taxon → Taxon → ℝ) (s scale : ℝ) (hscale : 0 < scale)
    (x i j u v : Taxon) (hcontrast : β u ≠ β v) :
    let H := fun y => scale * rootDepth β F s y
    let D := fun p q => scale * distance β F (T p q) p q
    corrected H D x i j / |H u - H v| = (β x + F (T i j)) / |β u - β v| := by
  sorry

abbrev Pair := Fin 3

def minimumLocus {L : ℕ} (z : Fin (L + 1) → Pair → ℝ) (j : Pair) : ℝ :=
  sInf (Set.range fun ell => z ell j)

/-- Theorem 1: once a correct coalescence is early, the corrected minimum is correct. -/
theorem minimum_selects_early {L : ℕ} (scores : Fin (L + 1) → Pair → ℝ)
    (truePair : Pair) (b : ℝ)
    (hEarly : ∃ ell, scores ell truePair < b)
    (hLate : ∀ other, other ≠ truePair → ∀ ell, b ≤ scores ell other) :
    ∀ other, other ≠ truePair → minimumLocus scores truePair < minimumLocus scores other := by
  sorry

def voteRate (t : ℝ) : ℝ :=
  let q := Real.exp (-t) / 3
  -Real.log (q + 2 * Real.sqrt (q * (1 - 2 * q)))

def earlyMoment (t η s : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..t, Real.exp (-y - s * η * (t - y))

def comparisonMGF (t η s : ℝ) : ℝ :=
  earlyMoment t η s / (1 + s) +
    Real.exp (-t) / 3 * (1 + 1 / (1 + s) + 1 / (1 - s))

def meanRate (t η : ℝ) : ℝ :=
  -Real.log (sInf ((fun s => comparisonMGF t η s) '' Ico 0 1))

/-- Theorem 2, the corrected mean matches the Roch clock formula at eta = 1. -/
theorem clock_mgf (t s : ℝ) (ht : 0 < t) (hs : s ∈ Ico 0 1) :
    comparisonMGF t 1 s =
      (3 * Real.exp (-s * t) - s ^ 2 * Real.exp (-t)) / (3 * (1 - s ^ 2)) := by
  sorry

/-- Theorem 2, strict monotonicity and the limiting optimal exponent. -/
theorem mean_rate_monotone (t : ℝ) (ht : 0 < t) :
    (∀ η η' : ℝ, 0 < η → η < η' → 0 < meanRate t η ∧
      meanRate t η < meanRate t η' ∧ meanRate t η' < t) ∧
      Tendsto (meanRate t) atTop (𝓝 t) := by
  sorry

/-- Corollary 1, the small-branch quadratic terms already separate the methods. -/
theorem small_rate_limits (η : ℝ) (hη : 0 < η) :
    Tendsto (fun t => meanRate t η / t ^ 2) (nhdsWithin 0 (Ioi 0)) (𝓝 (3 / 8 : ℝ)) ∧
    Tendsto (fun t => voteRate t / t ^ 2) (nhdsWithin 0 (Ioi 0)) (𝓝 (3 / 4 : ℝ)) := by
  sorry

/-- Corollary 1, the normalized large-branch mean exponent for an internal rate below one. -/
theorem long_branch_slow (η : ℝ) (hη : η ∈ Ioo 0 1) :
    Tendsto (fun t => meanRate t η - η * t) atTop (𝓝 (Real.log (2 * (1 - η)))) := by
  sorry

/-- Corollary 1, the comparison reverses below the ratio one half. -/
theorem long_branch_order (η : ℝ) (hη : 0 < η) :
    ((η < 1 / 2) → ∀ᶠ t in atTop, meanRate t η < voteRate t) ∧
    ((1 / 2 ≤ η) → ∀ᶠ t in atTop, voteRate t < meanRate t η) := by
  sorry

end

end NonclockTriples
