module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace CnAdditivity

open scoped BigOperators

/-- An integer count at each of the ordered bins. -/
abbrev Profile (m : ℕ) := Fin m → ℤ

def diploid {m : ℕ} : Profile m := fun _ => 2

def change {m : ℕ} (x : Profile m) (j : ℕ) (δ : ℤ) : Profile m :=
  fun i => if i.val = j then x i + δ else x i

/-- A virtual zero bin at the left gives the optional first-bin check. -/
def gradient {m : ℕ} (x : Profile m) (i : Fin m) : ℤ :=
  x i - if h : i.val > 0 then x ⟨i.val - 1, by omega⟩ else 0

noncomputable def proportion {m : ℕ} (firstBin : Bool) (x y : Profile m) : ℝ :=
  (∑ i : Fin m, if (firstBin = true ∨ i.val ≠ 0) ∧ gradient x i ≠ gradient y i
    then (1 : ℝ) else 0) / m

noncomputable def correction (K : ℕ) (firstBin : Bool) (p : ℝ) : ℝ :=
  let cap := (K : ℝ) / (K + 1)
  if firstBin then
    max 0 (-(Real.log (1 - min p (cap - 1 / 10^9) / cap + 1 / 10^10)) / (K + 1))
  else -(Real.log (1 - p / cap)) / (K + 1)

noncomputable def endpointDistance {m : ℕ} (K : ℕ) (firstBin : Bool)
    (x y : Profile m) : ℝ := correction K firstBin (proportion firstBin x y)

abbrev BinState (K : ℕ) := Fin (K + 1) × Fin (K + 1)

def shift (K : ℕ) (i : Fin (K + 1)) (δ : ℤ) : Fin (K + 1) :=
  ⟨min K ((i.val : ℤ) + δ).toNat, by omega⟩

def stateGradient {K : ℕ} (s : BinState K) : ℤ := (s.2.val : ℤ) - s.1.val

noncomputable def poissonMass (λ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-λ) * λ ^ n / n.factorial

noncomputable def lengthCDF (μ : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then 0 else ∑ n ∈ Finset.range (l + 1), poissonMass μ n

noncomputable def leftRate (μ : ℝ) (m i : ℕ) : ℝ :=
  if i = 0 then 0 else lengthCDF μ i / m

noncomputable def bothRate (μ : ℝ) (m i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range i, (1 - lengthCDF μ (j + 1))) / m

/-- Six clipped event shifts and complementary self weight, at rate two. -/
noncomputable def eventStep (K m : ℕ) (λ μ : ℝ) (i : ℕ)
    (s t : BinState K) : ℝ :=
  let L := λ * leftRate μ m i / 4
  let R := λ / (4 * m)
  let B := λ * bothRate μ m i / 4
  let flag := fun x : BinState K => if x = t then (1 : ℝ) else 0
  (1 - 2 * (L + R + B)) * flag s +
    ∑ δ ∈ ({(-1 : ℤ), 1} : Finset ℤ),
      L * flag (shift K s.1 δ, s.2) + R * flag (s.1, shift K s.2 δ) +
        B * flag (shift K s.1 δ, shift K s.2 δ)

noncomputable def trans (K m : ℕ) (λ μ : ℝ) (i k : ℕ)
    (s t : BinState K) : ℝ :=
  ∑' n : ℕ, poissonMass (2 * k) n * ((eventStep K m λ μ i :
    Matrix (BinState K) (BinState K) ℝ) ^ n) s t

def start (K i : ℕ) (hK : 2 ≤ K) : BinState K :=
  let two : Fin (K + 1) := ⟨2, by omega⟩
  if i = 0 then (⟨0, by omega⟩, two) else (two, two)

noncomputable def populationLeg (K m : ℕ) (hK : 2 ≤ K) (λ μ : ℝ)
    (firstBin : Bool) (depth leg : ℕ) : ℝ :=
  correction K firstBin ((∑ i ∈ Finset.range m,
    if firstBin = true ∨ i ≠ 0 then
      1 - ∑ s : BinState K, trans K m λ μ i depth (start K i hK) s *
        ∑ t : BinState K, if stateGradient s = stateGradient t
          then trans K m λ μ i leg s t else 0
    else 0) / m)

noncomputable def sconceOffRate {K : ℕ} (α β γ : ℝ) (s t : BinState K) : ℝ :=
  let dx := (t.1.val : ℤ) - s.1.val
  let dy := (t.2.val : ℤ) - s.2.val
  let single := fun δ : ℤ => if |δ| = 1 then α + β else β
  if s = t then 0 else if dx = 0 then single dy else if dy = 0 then single dx
  else if dx = dy then γ * single dx else 0

noncomputable def sconceGenerator (K : ℕ) (α β γ : ℝ)
    (s t : BinState K) : ℝ :=
  if s = t then -(∑ z : BinState K, sconceOffRate α β γ s z)
  else sconceOffRate α β γ s t

/-- Transition law of a finite CTMC with generator Q, given via the forward equation. -/
structure GeneratorLaw {S : Type} [Fintype S] [DecidableEq S] (Q : S → S → ℝ)
    (P : ℝ → S → S → ℝ) : Prop where
  atZero : ∀ s t, P 0 s t = if s = t then 1 else 0
  nonnegative : ∀ t ≥ 0, ∀ s u, 0 ≤ P t s u
  positive : ∀ t > 0, ∀ s u, 0 < P t s u
  normalized : ∀ t ≥ 0, ∀ s, ∑ u, P t s u = 1
  derivative : ∀ (f : S → ℝ) t s, HasDerivAt (fun r => ∑ u, P r s u * f u)
    (∑ u, P t s u * ∑ v, Q u v * f v) t

structure PairTime where
  shared : ℝ
  left : ℝ
  right : ℝ
  shared_nonneg : 0 ≤ shared
  left_pos : 0 < left
  right_pos : 0 < right

noncomputable def binnedJoint {K : ℕ} (P : ℝ → BinState K → BinState K → ℝ)
    (root : BinState K) (T : PairTime) (s t : BinState K) : ℝ :=
  ∑ anc, P T.shared root anc *
    P T.left anc (s.1, t.1) * P T.right anc (s.2, t.2)

noncomputable def normalizedTransition {K : ℕ}
    (J : BinState K → BinState K → ℝ) (s t : BinState K) : ℝ :=
  J s t / ∑ u, J s u

noncomputable def normalizedSecondMoment {S : Type} [Fintype S]
    (P : ℝ → S → S → ℝ) (root : S) (f : S → ℝ) (κ t : ℝ) : ℝ :=
  Real.exp (2 * κ * t) * ∑ u, P t root u * (f u)^2

noncomputable def observedLaw {K : ℕ} (M : BinState K → BinState K → ℝ)
    (initial : BinState K → ℝ) (emit₀ emit₁ : BinState K → ℕ × ℕ → ℝ)
    (x y : ℕ × ℕ) : ℝ :=
  ∑ s, ∑ t, initial s * M s t * emit₀ s x * emit₁ t y

noncomputable def negativeBinomial (r p : ℝ) (n : ℕ) : ℝ :=
  Real.rpow p r * (1 - p)^n * ∏ k ∈ Finset.range n, (r + k) / (k + 1)

end CnAdditivity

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
