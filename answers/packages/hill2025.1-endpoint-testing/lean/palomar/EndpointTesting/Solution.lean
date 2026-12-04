import EndpointTesting.Model

open MeasureTheory

namespace EndpointTestingDraft

theorem hellinger_endpoint_expansion (M : RateModel) (d0 : ℝ) (hd0 : 0 < d0) :
    ∃ C f0 : ℝ, 0 < C ∧ 0 < f0 ∧ f0 < min (1 / 2) (d0 / 2) ∧
      ∀ d f : ℝ, d0 ≤ d → 0 < f → f < f0 →
        |hellingerSquared M d (d - f) -
          M.a * M.g M.a * f ^ 2 * Real.log (1 / f) / (4 * d)| ≤ C * f ^ 2 / d := by
  sorry

theorem scaled_sample_order (M : RateModel) (d0 eps : ℝ)
    (hd0 : 0 < d0) (heps : 0 < eps) (heps' : eps < 1 / 2) :
    ∃ c C f0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < f0 ∧ f0 < min (1 / 2) (d0 / 2) ∧
      ∀ d f : ℝ, d0 ≤ d → 0 < f → f < f0 → ∀ m : ℕ, 0 < m →
        ((∀ test : (Fin m → ℝ) → Bool, Measurable test →
          BothAtMost (realErrors M d f test) eps → c * sampleScale d f ≤ (m : ℝ)) ∧
         (C * sampleScale d f ≤ (m : ℝ) →
           ∃ test : (Fin m → ℝ) → Bool, Measurable test ∧
             BothAtMost (realErrors M d f test) eps)) := by
  sorry

theorem clipped_test_attains_order (M : RateModel) (d0 eps : ℝ)
    (hd0 : 0 < d0) (heps : 0 < eps) (heps' : eps < 1 / 2) :
    ∃ eta C f0 : ℝ, 0 < eta ∧ 0 < C ∧ 0 < f0 ∧ f0 < min (1 / 2) (d0 / 2) ∧
      ∀ d f : ℝ, d0 ≤ d → 0 < f → f < f0 → ∀ m : ℕ, 0 < m →
        C * sampleScale d f ≤ (m : ℝ) →
          BothAtMost (realErrors M d f (clippedDecision (m := m) M d f eta)) eps := by
  sorry

theorem fixed_site_count_order (M : RateModel) (lambda d eps : ℝ) (k : ℕ)
    (hlambda : 0 < lambda) (hd : 0 < d) (heps : 0 < eps) (heps' : eps < 1 / 2)
    (hk : 0 < k) :
    ∃ c C f0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < f0 ∧ f0 < min (1 / 2) (d / 2) ∧
      ∀ f : ℝ, 0 < f → f < f0 → ∀ m : ℕ, 0 < m →
        ((∀ test : (Fin m → Fin (k + 1)) → Bool,
          BothAtMost (countErrors M lambda d f test) eps → c / f ^ 2 ≤ (m : ℝ)) ∧
         (C / f ^ 2 ≤ (m : ℝ) →
           ∃ test : (Fin m → Fin (k + 1)) → Bool,
             BothAtMost (countErrors M lambda d f test) eps)) := by
  sorry

theorem growing_site_count_attains_scaled_order (M : RateModel) (lambda d0 eps : ℝ)
    (hlambda : 0 < lambda) (hd0 : 0 < d0) (heps : 0 < eps) (heps' : eps < 1 / 2) :
    ∃ C f0 : ℝ, 0 < C ∧ 0 < f0 ∧ f0 < min (1 / 2) (d0 / 2) ∧
      ∀ d f : ℝ, d0 ≤ d → 0 < f → f < f0 →
        ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ m : ℕ, 0 < m →
          C * sampleScale d f ≤ (m : ℝ) →
            ∃ test : (Fin m → Fin (k + 1)) → Bool,
              BothAtMost (countErrors M lambda d f test) eps := by
  sorry

end EndpointTestingDraft
