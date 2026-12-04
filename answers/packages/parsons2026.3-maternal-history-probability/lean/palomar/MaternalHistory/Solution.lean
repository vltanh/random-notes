module

public import MaternalHistory.Defs

set_option autoImplicit false

@[expose] public section

namespace MaternalHistoryChallenge

open MaternalHistory

open scoped BigOperators

theorem pruned_side_law (λ μ ℓ T₁ T₂ : ℝ)
    (hλ : 0 ≤ λ) (hμ : 0 ≤ μ) (hℓ : 0 ≤ ℓ) (h₁ : 0 ≤ T₁) (h₂ : 0 ≤ T₂) :
    let A := survival λ μ T₁
    let B := survival λ μ T₂
    (∑' n : ℕ, lineageMass λ μ ℓ n * n * ((1-A)*(1-B))^(n-1) * A*B) =
      oneLineageBoth λ μ ℓ T₁ T₂ := by
  sorry

theorem pruned_weighted_multicopy (b : Taxon → ℝ)
    (valid : ∀ i, 0 ≤ b i ∧ b i < 1) (r : ℕ) :
    (∑' z : Taxon → ℕ,
      if r ≤ (Finset.univ.filter (fun i => 2 ≤ z i)).card then
        ∏ i, (z i : ℝ)*positiveGeom (b i) (z i) else 0) =
    (∏ i, (1 - b i)⁻¹) * bernoulliTail (fun i => 2*b i-(b i)^2) r := by
  sorry

theorem subcritical_terminal_bound (λ μ T : ℝ)
    (hλ : 0 ≤ λ) (hμ : λ < μ) (hT : 0 ≤ T) :
    extraCopyProb λ μ T ≤ λ/μ := by
  sorry

theorem no_loss_raw_maternal_closed_form (λ T : ℝ)
    (hλ : 0 ≤ λ) (hT : 0 ≤ T) (j : ℕ) (hj : 1 ≤ j) :
    terminalMass λ 0 0 T j = Real.exp (-λ*T) *
      (1 - Real.exp (-λ*T))^(j-1)/(j-1).factorial := by
  sorry

theorem width_exposure_bound (λ c T : ℝ)
    (hλ : 0 ≤ λ) (hc : 0 < c) (hT : 0 ≤ T) :
    pairExposure λ c T ≤ (λ+λ^2*T)*(1-Real.exp (-c*T))/c := by
  sorry

theorem weighted_truncation_bound (m : ℝ) (hm : 0 ≤ m) (K : ℕ)
    (h : m/(K+2) * (((K+3:ℕ):ℝ)/(K+2))^4 < 1) :
    (∑' n : ℕ, weightedPoisson m (K+1+n)) ≤
      weightedPoisson m (K+1)/(1 - m/(K+2) * (((K+3:ℕ):ℝ)/(K+2))^4) := by
  sorry

end MaternalHistoryChallenge
