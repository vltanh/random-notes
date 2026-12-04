module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace MaternalHistory

open scoped BigOperators

abbrev Taxon := Fin 4

noncomputable def survival (λ μ T : ℝ) : ℝ :=
  if λ = μ then 1 / (1 + λ*T)
  else (λ - μ) / (λ - μ * Real.exp (-(λ - μ)*T))

noncomputable def extraCopyProb (λ μ T : ℝ) : ℝ :=
  if λ = μ then λ*T / (1 + λ*T)
  else λ * (1 - Real.exp (-(λ-μ)*T)) / (λ - μ * Real.exp (-(λ-μ)*T))

noncomputable def positiveGeom (b : ℝ) (copies : ℕ) : ℝ :=
  if copies = 0 then 0 else (1-b)*b^(copies-1)

noncomputable def lineageMass (λ μ T : ℝ) (copies : ℕ) : ℝ :=
  if copies = 0 then 1 - survival λ μ T
  else survival λ μ T * positiveGeom (extraCopyProb λ μ T) copies

noncomputable def generatingDerivative (λ μ T s : ℝ) : ℝ :=
  let a := survival λ μ T
  let b := extraCopyProb λ μ T
  a * (1-b)/(1-b*s)^2

noncomputable def oneLineageBoth (λ μ internal T₁ T₂ : ℝ) : ℝ :=
  let a := survival λ μ T₁
  let b := survival λ μ T₂
  generatingDerivative λ μ internal ((1-a)*(1-b)) * a * b

noncomputable def bernoulliTail (p : Taxon → ℝ) (r : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset Taxon).powerset,
    if r ≤ S.card then ∏ i : Taxon, if i ∈ S then p i else 1 - p i else 0

noncomputable def prunedEnvelope (λ μ left right : ℝ) (T : Taxon → ℝ)
    (r : ℕ) : ℝ :=
  oneLineageBoth λ μ left (T 0) (T 1) * oneLineageBoth λ μ right (T 2) (T 3) *
    bernoulliTail (fun i => extraCopyProb λ μ (T i)) r

noncomputable def daughterAlive (λ μ T s : ℝ) : ℝ :=
  Real.exp (-(λ+μ)*(T-s))

noncomputable def daughterLost (λ μ T s : ℝ) : ℝ :=
  if λ+μ = 0 then 0 else μ/(λ+μ) * (1-daughterAlive λ μ T s)

noncomputable def killingWeight (λ μ T U : ℝ) : ℝ :=
  Real.exp (-λ*U + λ * ∫ t in (0:ℝ)..U, daughterLost λ μ T t)

noncomputable def orderedMass (λ μ c T : ℝ) (m k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j+1, U =>
    ∫ t in (0:ℝ)..U, orderedMass λ μ c T m k j t *
      daughterAlive λ μ T t * Real.exp (-c*(m+k-(j+1):ℕ)*t)

noncomputable def terminalMass (λ μ c T : ℝ) (j : ℕ) : ℝ :=
  let maternal := if j = 0 then 0 else Real.exp (-μ*T) * killingWeight λ μ T T *
      λ^(j-1) * orderedMass λ μ c T 1 (j-1) (j-1) T
  let noMaternal := ∫ U in (0:ℝ)..T,
      μ * Real.exp (-μ*U) * killingWeight λ μ T U *
        λ^j * orderedMass λ μ c T 0 j j U
  maternal + noMaternal

noncomputable def strictTerm (λ μ left right cL cR : ℝ)
    (T c : Taxon → ℝ) (r : ℕ) (j : Taxon → ℕ) : ℝ :=
  if (∀ i, 1 ≤ j i) ∧ r ≤ (Finset.univ.filter (fun i => 2 ≤ j i)).card then
    (∏ i, terminalMass λ μ (c i) (T i) (j i)) *
      Real.exp (-(λ+μ)*(left+right)
        - cL*left*(j 0 + j 1).choose 2 - cR*right*(j 2 + j 3).choose 2)
  else 0

noncomputable def pairExposure (λ c T : ℝ) : ℝ :=
  λ * (∫ s in (0:ℝ)..T, Real.exp (-c*s)) +
    λ^2 * (∫ s in (0:ℝ)..T, (T-s)*Real.exp (-c*s))

noncomputable def poissonPoint (m : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-m) * m^n / n.factorial

noncomputable def weightedPoisson (m : ℝ) (n : ℕ) : ℝ :=
  (1+(n:ℝ))^4*poissonPoint m n

end MaternalHistory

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
