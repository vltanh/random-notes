module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace AnchorThreshold

open scoped BigOperators

abbrev Taxon := Fin 4

inductive Split where
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq

inductive Flavor where
  | classes | exclusion

noncomputable def gamma : Flavor → ℝ
  | .classes => 8/675
  | .exclusion => 2/45

noncomputable def terminalFactor (μ T c : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, Real.exp (-μ*(T-t)-c*t)

noncomputable def doubleTerminal (λ μ T c : ℝ) : ℝ :=
  λ * terminalFactor (λ+μ) T c

noncomputable def pairing (R : Taxon → ℝ) : Split → ℝ
  | .ab_cd => R 0 * R 1 + R 2 * R 3
  | .ac_bd => R 0 * R 2 + R 1 * R 3
  | .ad_bc => R 0 * R 3 + R 1 * R 2

noncomputable def leading (flavor : Flavor) (h μ : ℝ)
    (duration rate : Taxon → ℝ) (candidate : Split) : ℝ :=
  let R := fun i => terminalFactor μ (duration i) (rate i)
  h + gamma flavor * (pairing R .ab_cd - pairing R candidate)

noncomputable def towardZero : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)

noncomputable def referenceGap (flavor : Flavor) (λ μ ℓ_L ℓ_R c_L c_R : ℝ)
    (duration rate : Taxon → ℝ) (candidate : Split) : ℝ :=
  let L := c_L*ℓ_L+c_R*ℓ_R
  let noEvent := Real.exp (-(λ+μ)*((∑ i, duration i)+ℓ_L+ℓ_R))
  let terminal := fun i => doubleTerminal λ μ (duration i) (rate i)
  noEvent * (1 - Real.exp (-L) + gamma flavor *
    (pairing terminal .ab_cd - pairing terminal candidate))

noncomputable def birthSecondMoment (λ ℓ : ℝ) : ℝ :=
  let p := Real.exp (-λ*ℓ)
  (2-p)/p^2

noncomputable def errorBound (λ ℓ_L ℓ_R c_L c_R : ℝ) (duration : Taxon → ℝ) : ℝ :=
  let T := ∑ i, duration i
  let q := λ * max (max (duration 0) (duration 1)) (max (duration 2) (duration 3))
  Real.exp (λ*T) * (birthSecondMoment λ ℓ_L * birthSecondMoment λ ℓ_R -
    Real.exp (-λ*(ℓ_L+ℓ_R))) + 120*q^3/(1-11*q/4) +
      120*(c_L*ℓ_L + c_R*ℓ_R)*(1-Real.exp (-λ*T))

/-- The finite error comparison established from DLCoal in the manuscript. -/
def CoupledGap (g : ℝ) (flavor : Flavor) (λ μ ℓ_L ℓ_R c_L c_R : ℝ)
    (duration rate : Taxon → ℝ) (candidate : Split) : Prop :=
  |g-referenceGap flavor λ μ ℓ_L ℓ_R c_L c_R duration rate candidate| ≤
    errorBound λ ℓ_L ℓ_R c_L c_R duration

noncomputable def maxAlternative (R : Taxon → ℝ) : ℝ :=
  max (pairing R .ac_bd) (pairing R .ad_bc)

noncomputable def exampleRates (i : Taxon) : ℝ := if i = 0 ∨ i = 2 then 1 else 2

end AnchorThreshold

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
