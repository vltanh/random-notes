import Mathlib

open MeasureTheory
open scoped BigOperators

namespace EndpointTestingDraft

/-- A rate density specified on its compact, positive support interval. -/
structure RateModel where
  a : ℝ
  b : ℝ
  g : ℝ → ℝ
  a_pos : 0 < a
  ab : a < b
  positive : ∀ r ∈ Set.Icc a b, 0 < g r
  lipschitz : ∃ L : ℝ≥0,
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x - g y| ≤ (L : ℝ) * |x - y|
  normalized : (∫ r in a..b, g r) = 1

/-- Density of the observed scaled height R(s + E), with E exponential of rate one. -/
noncomputable def density (M : RateModel) (s t : ℝ) : ℝ :=
  if t < M.a * s then 0 else
    ∫ r in M.a..min M.b (t / s), M.g r / r * Real.exp (s - t / r)

noncomputable def hellingerSquared (M : RateModel) (s u : ℝ) : ℝ :=
  ∫ t : ℝ, (Real.sqrt (density M s t) - Real.sqrt (density M u t)) ^ 2

noncomputable def sampleDensity {m : ℕ} (M : RateModel) (s : ℝ)
    (t : Fin m → ℝ) : ℝ :=
  ∏ j, density M s (t j)

/-- The test outputs true when it chooses the lower species height. -/
noncomputable def realErrors {m : ℕ} (M : RateModel) (d f : ℝ)
    (chooseLower : (Fin m → ℝ) → Bool) : ℝ × ℝ :=
  (∫ t : Fin m → ℝ, if chooseLower t then sampleDensity M d t else 0,
   ∫ t : Fin m → ℝ, if chooseLower t then 0 else sampleDensity M (d - f) t)

def BothAtMost (errors : ℝ × ℝ) (eps : ℝ) : Prop :=
  errors.1 ≤ eps ∧ errors.2 ≤ eps

noncomputable def sampleScale (d f : ℝ) : ℝ :=
  d / (f ^ 2 * Real.log (1 / f))

noncomputable def clippedScore (M : RateModel) (d f eta t : ℝ) : ℝ :=
  if t ∈ Set.Icc (M.a * d) (M.a * d + eta) then
    1 / (t - M.a * d + M.a * f) else 0

noncomputable def clippedMean (M : RateModel) (d f eta s : ℝ) : ℝ :=
  ∫ t : ℝ, clippedScore M d f eta t * density M s t

noncomputable def clippedSecondMoment (M : RateModel) (d f eta s : ℝ) : ℝ :=
  ∫ t : ℝ, (clippedScore M d f eta t) ^ 2 * density M s t

noncomputable def clippedDecision {m : ℕ} (M : RateModel) (d f eta : ℝ)
    (t : Fin m → ℝ) : Bool :=
  decide ((clippedMean M d f eta d + clippedMean M d f eta (d - f)) / 2 ≤
    (∑ j, clippedScore M d f eta (t j)) / (m : ℝ))

noncomputable def mismatch (lambda t : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (1 - Real.exp (-lambda * t))

/-- Marginal probability of j mismatches among k sites at one locus. -/
noncomputable def countMass (M : RateModel) (lambda s : ℝ) (k : ℕ)
    (j : Fin (k + 1)) : ℝ :=
  ∫ t : ℝ, density M s t * (Nat.choose k j.val : ℝ) *
    (mismatch lambda t) ^ j.val * (1 - mismatch lambda t) ^ (k - j.val)

noncomputable def countSampleMass {k m : ℕ} (M : RateModel) (lambda s : ℝ)
    (j : Fin m → Fin (k + 1)) : ℝ :=
  ∏ i, countMass M lambda s k (j i)

noncomputable def countErrors {k m : ℕ} (M : RateModel) (lambda d f : ℝ)
    (chooseLower : (Fin m → Fin (k + 1)) → Bool) : ℝ × ℝ :=
  (∑ j : Fin m → Fin (k + 1),
    if chooseLower j then countSampleMass M lambda d j else 0,
   ∑ j : Fin m → Fin (k + 1),
    if chooseLower j then 0 else countSampleMass M lambda (d - f) j)

end EndpointTestingDraft
