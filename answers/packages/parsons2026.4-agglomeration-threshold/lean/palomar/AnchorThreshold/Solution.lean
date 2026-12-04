module

public import AnchorThreshold.Defs

set_option autoImplicit false

@[expose] public section

namespace AnchorThresholdChallenge

open AnchorThreshold

open scoped BigOperators

theorem paired_order (x y z w : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) :
    x*z+y*w ≤ x*y+z*w ∧ x*w+y*z ≤ x*y+z*w := by
  sorry

theorem relative_threshold (D : ℝ) (h : 0 ≤ D) :
    gamma .classes * D = (4/15) * (gamma .exclusion * D) := by
  sorry

theorem coupled_quadratic_limit
    (g : ℝ → Split → ℝ) (flavor : Flavor) (μ c_L c_R u_L u_R : ℝ)
    (hμ : 0 ≤ μ) (hL : 0 < c_L) (hR : 0 < c_R)
    (huL : 0 ≤ u_L) (huR : 0 ≤ u_R)
    (T c : Taxon → ℝ) (posT : ∀ i, 0 < T i) (posc : ∀ i, 0 < c i)
    (duration : ℝ → Taxon → ℝ) (ℓ_L ℓ_R : ℝ → ℝ) (s : Split)
    (different : s ≠ .ab_cd)
    (limits_T : ∀ i, Asymptotics.IsBigO towardZero
      (fun λ => duration λ i-T i) (fun λ => λ^2))
    (limit_L : Asymptotics.IsBigO towardZero (fun λ => ℓ_L λ-u_L*λ^2) (fun λ => λ^3))
    (limit_R : Asymptotics.IsBigO towardZero (fun λ => ℓ_R λ-u_R*λ^2) (fun λ => λ^3))
    (coupled : ∀ᶠ λ in towardZero,
      CoupledGap (g λ s) flavor λ μ (ℓ_L λ) (ℓ_R λ) c_L c_R (duration λ) c s) :
    Filter.Tendsto (fun λ => g λ s / (Real.exp (-μ*∑ i, T i)*λ^2)) towardZero
      (nhds (leading flavor (c_L*u_L+c_R*u_R) μ T c s)) := by
  sorry

theorem strict_phase (h μ : ℝ) (T c : Taxon → ℝ) (flavor : Flavor) :
    let R := fun i => terminalFactor μ (T i) (c i)
    let critical := gamma flavor * (maxAlternative R-pairing R .ab_cd)
    (h > critical → (∀ s, s ≠ .ab_cd → 0 < leading flavor h μ T c s)) ∧
      (h < critical → (∃ s, s ≠ .ab_cd ∧ leading flavor h μ T c s < 0)) := by
  sorry

theorem fixed_positive_loss_example (g : Flavor → Split → ℝ)
    (letParams : let λ : ℝ := 1/10^10
      let ℓ := λ^2/5000
      ∀ flavor s, s ≠ .ab_cd →
        CoupledGap (g flavor s) flavor λ 1 ℓ ℓ 1 1 (fun _ => 1) exampleRates s) :
    0 < g .classes .ac_bd ∧ 0 < g .classes .ad_bc ∧ g .exclusion .ac_bd < 0 := by
  sorry

end AnchorThresholdChallenge
