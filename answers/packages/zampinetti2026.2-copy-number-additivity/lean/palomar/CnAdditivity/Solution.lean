module

public import CnAdditivity.Defs

set_option autoImplicit false

@[expose] public section

namespace CnAdditivityChallenge

open CnAdditivity

open scoped BigOperators

theorem finite_quartet (firstBin : Bool) :
    let base : Profile 1000 := diploid
    let u := change base 10 1
    let a := change (change u 10 (-1)) 20 1
    let b := change (change u 10 (-1)) 30 1
    let c := change base 40 1
    let d := change base 50 1
    let D := endpointDistance 8 firstBin
    let within := D a u + D b u + D c base + D d base
    within > D a base + D c base + D b base + D d base ∧
      D a base + D c base + D b base + D d base =
        D a base + D d base + D b base + D c base := by
  sorry

theorem direct_triangle_obstruction (firstBin : Bool) :
    let x : Profile 1000 := diploid
    let y := change x 10 1
    let z := change y 20 1
    let D := endpointDistance 8 firstBin
    D x z > D x y + D y z := by
  sorry

theorem population_quartet_default (firstBin : Bool) :
    let F := populationLeg 8 1000 (by decide) 5 200 firstBin
    let within := F 0 1 + F 0 2 + F 2 1 + F 2 2
    let ac_bd := F 0 1 + F 0 3 + F 1 1 + F 1 3
    let ad_bc := F 0 1 + F 0 4 + F 1 1 + F 1 2
    within < ad_bc ∧ 1 / 10^4 < ac_bd - ad_bc ∧ ac_bd - ad_bc < 2 / 10^4 := by
  sorry

theorem population_quartet_small_rate :
    ∃ δ : ℝ, 0 < δ ∧ ∀ λ : ℝ, 0 < λ → λ < δ →
      let F := populationLeg 8 1000 (by decide) λ 200 false
      let within := F 0 1 + F 0 2 + F 2 1 + F 2 2
      let ac_bd := F 0 1 + F 0 3 + F 1 1 + F 1 3
      let ad_bc := F 0 1 + F 0 4 + F 1 1 + F 1 2
      within < ad_bc ∧ ad_bc < ac_bd := by
  sorry

theorem eigen_moment_increasing {S : Type} [Fintype S] [DecidableEq S]
    (Q : S → S → ℝ) (P : ℝ → S → S → ℝ) (law : GeneratorLaw Q P)
    (off : ∀ s t, s ≠ t → 0 ≤ Q s t)
    (rows : ∀ s, ∑ t, Q s t = 0) (root : S)
    (f : S → ℝ) (κ : ℝ) (positiveκ : 0 < κ)
    (eigen : ∀ s, ∑ t, Q s t * f t = -κ * f s)
    (vary : ∃ s t, 0 < Q s t ∧ f s ≠ f t) :
    StrictMonoOn (normalizedSecondMoment P root f κ) (Set.Ici 0) := by
  sorry

theorem sconce_times_identifiable (K : ℕ) (hK : 2 ≤ K) (α β γ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (rate_pos : 0 < α + β)
    (P : ℝ → BinState K → BinState K → ℝ)
    (law : GeneratorLaw (sconceGenerator K α β γ) P)
    (T T' : PairTime)
    (same : normalizedTransition (binnedJoint P (start K 1 hK) T) =
      normalizedTransition (binnedJoint P (start K 1 hK) T')) :
    T = T' := by
  sorry

theorem known_emission_transition_identifiable (K : ℕ)
    (M M' : BinState K → BinState K → ℝ)
    (initial initial' : BinState K → ℝ)
    (positive : ∀ s, 0 < initial s) (positive' : ∀ s, 0 < initial' s)
    (normalized : ∀ s, ∑ t, M s t = 1)
    (normalized' : ∀ s, ∑ t, M' s t = 1)
    (emit₀ emit₁ : BinState K → ℕ × ℕ → ℝ)
    (indep₀ : LinearIndependent ℝ emit₀) (indep₁ : LinearIndependent ℝ emit₁)
    (same : observedLaw M initial emit₀ emit₁ = observedLaw M' initial' emit₀ emit₁) :
    M = M' := by
  sorry

theorem negative_binomial_independent {S : Type} [Fintype S]
    (r p : S → ℝ) (hr : ∀ s, 0 < r s) (hp : ∀ s, 0 < p s ∧ p s < 1)
    (distinct : Function.Injective (fun s => (r s, p s))) :
    LinearIndependent ℝ (fun s => negativeBinomial (r s) (p s)) := by
  sorry

end CnAdditivityChallenge
