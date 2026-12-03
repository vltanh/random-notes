module

public import CamusQuartetStop.Main

@[expose] public section

open scoped BigOperators

open CamusQuartetStop

namespace CamusQuartetStopChallenge

theorem msc_excess
    {State : Type*} [Fintype State] (w length : State → ℝ)
    (display : State → Resolution) (hw : isLaw w)
    (hpos : ∀ s, 0 < w s ∧ 0 < length s)
    (hmissing : ∃ q : Resolution, ∀ s, display s ≠ q) (q : Resolution) :
    excess (mixture w length display) q =
      ∑ s, w s * (if display s = q then 1 - Real.exp (-length s) else 0) ∧
    (0 < excess (mixture w length display) q ↔ ∃ s, display s = q) :=
  CamusQuartetStop.msc_excess w length display hw hpos hmissing q

theorem simultaneous_filter
    {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a)) (hℓ : 0 < ℓ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η) :
    simultaneousFailure law truth ε η ≤
      6 * (Fintype.card A : ℝ) * Real.exp (-(ℓ : ℝ) * ε^2 / 2) :=
  CamusQuartetStop.simultaneous_filter law truth hlaw htruth hℓ ε η hε hη herror

theorem lower_bound_and_saturation
    {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified trueGain : Finset Q)
    (hsub : certified ⊆ trueGain) (F : Finset E)
    (hF : F ⊆ edges) (hcompatible : compatible F) (hcovers : covers gain F trueGain) :
    coverBudget edges compatible gain certified ≤ coverBudget edges compatible gain trueGain ∧
    coverBudget edges compatible gain trueGain ≤ F.card ∧
    (∀ k : ℕ, coverBudget edges compatible gain certified ≤ k ↔
      scoreAt edges compatible gain certified k = certified.card) :=
  CamusQuartetStop.lower_bound_and_saturation edges compatible gain certified trueGain hsub F hF hcompatible hcovers

theorem packing_lower_bound
    {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified witness : Finset Q) (hw : witness ⊆ certified)
    (hdisjoint : ∀ q ∈ witness, ∀ r ∈ witness, q ≠ r →
      Disjoint (support edges gain q) (support edges gain r)) :
    (witness.card : WithTop ℕ) ≤ coverBudget edges compatible gain certified :=
  CamusQuartetStop.packing_lower_bound edges compatible gain certified witness hw hdisjoint

theorem clade_witness_separation
    {Taxon E Q : Type*} [DecidableEq Taxon] [DecidableEq Q]
    (edges : Finset E) (gain : E → Finset Q)
    (clade : Q → Finset Taxon) (recipient : E → Finset Taxon)
    (tips : Q → Finset Taxon) (family : Set (Finset Taxon))
    (hlaminar : laminar family)
    (hclade : ∀ q, clade q ∈ family ∧ tips q ⊆ clade q)
    (hrecipient : ∀ e, recipient e ∈ family)
    (hchanged : ∀ e q, q ∈ gain e → ¬ Disjoint (recipient e) (tips q) ∧
      ¬ tips q ⊆ recipient e)
    (q r : Q) (hdisjoint : Disjoint (clade q) (clade r)) :
    Disjoint (support edges gain q) (support edges gain r) :=
  CamusQuartetStop.clade_witness_separation edges gain clade recipient tips family hlaminar hclade hrecipient hchanged q r hdisjoint

theorem caterpillar_plateau :
    scoreAt plateauEdges plateauCompatible plateauGain targets 0 = 0 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 1 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 2 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 3 = 3 :=
  CamusQuartetStop.caterpillar_plateau

theorem hidden_gall
    {Ω : Type*} (joined separate : Ω → ℝ)
    (λ x y : ℝ) (hλ : 0 < λ ∧ λ < 1) (hx : 0 < x) (hy : 0 < y) :
    ∃ stem : ℝ, 0 < stem ∧
      ∀ ω, (1 - λ) * stemLaw joined separate (Real.exp (-x)) ω +
            λ * stemLaw joined separate (Real.exp (-(x+y))) ω =
          stemLaw joined separate (Real.exp (-stem)) ω :=
  CamusQuartetStop.hidden_gall joined separate λ x y hλ hx hy

theorem rare_reticulation
    {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (λ : ℝ)
    (hλ : 0 ≤ λ ∧ λ ≤ 1) (ℓ : ℕ) :
    totalVariation
      (productLaw ℓ (fun ω => (1-λ) * base ω + λ * altered ω))
      (productLaw ℓ base) ≤ 1 - (1 - λ)^ℓ :=
  CamusQuartetStop.rare_reticulation base altered hbase halt λ hλ ℓ

end CamusQuartetStopChallenge
