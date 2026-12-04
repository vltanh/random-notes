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
