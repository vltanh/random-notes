module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace PairMoments

open scoped BigOperators

abbrev BinState (K : ℕ) := Fin (K + 1) × Fin (K + 1)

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

noncomputable def nbMass (r p : ℝ) (n : ℕ) : ℝ :=
  Real.rpow p r * (1 - p)^n * ∏ k ∈ Finset.range n, (r + k) / (k + 1)

def category {K : ℕ} (cuts : Fin K → ℕ) (read : ℕ) : Fin (K + 1) :=
  ⟨(Finset.univ.filter (fun i => cuts i < read)).card, by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin K)))
      (p := fun i => cuts i < read)
    simp at h
    omega⟩

noncomputable def emissionMatrix {K : ℕ} (r p : Fin (K + 1) → ℝ)
    (cuts : Fin K → ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  fun u b => ∑' n : ℕ, if category cuts n = b then nbMass (r u) (p u) n else 0

noncomputable def observedScore {K : ℕ}
    (D₀ F D₁ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ := D₀ * F * D₁.transpose

def IsDistribution {S : Type} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1

def IsStochastic {S : Type} [Fintype S] (M : S → S → ℝ) : Prop :=
  ∀ s, IsDistribution (M s)

structure GeneratorLaw {S : Type} [Fintype S] [DecidableEq S]
    (Q : S → S → ℝ) (P : ℝ → S → S → ℝ) : Prop where
  atZero : ∀ s t, P 0 s t = if s = t then 1 else 0
  rows : ∀ t ≥ 0, IsStochastic (P t)
  positive : ∀ t > 0, ∀ s u, 0 < P t s u
  semigroup : ∀ a b, 0 ≤ a → 0 ≤ b → ∀ s t,
    P (a + b) s t = ∑ u, P a s u * P b u t
  derivative : ∀ (f : S → ℝ) t s, HasDerivAt (fun r => ∑ u, P r s u * f u)
    (∑ u, P t s u * ∑ v, Q u v * f v) t

noncomputable def H {S : Type} [Fintype S] (P : ℝ → S → S → ℝ)
    (root : S) (f : S → ℝ) (κ t : ℝ) : ℝ :=
  Real.exp (2 * κ * t) * ∑ y, P t root y * (f y)^2

noncomputable def jumpVariance {S : Type} [Fintype S] (Q : S → S → ℝ)
    (f : S → ℝ) (s : S) : ℝ := ∑ y, Q s y * (f y - f s)^2

noncomputable def transitionEnvelope {K : ℕ}
    (P : ℝ → BinState K → BinState K → ℝ) (τ : ℝ) (z : Fin (K + 1)) : ℝ :=
  Finset.univ.inf' ⟨((0, 0), 0), Finset.mem_univ _⟩
    (fun (b : BinState K × Fin (K + 1)) =>
      P τ b.1 (b.2, z) / ∑ v, P τ b.1 (b.2, v))

noncomputable def pairJoint {K : ℕ}
    (P : ℝ → BinState K → BinState K → ℝ)
    (root : BinState K) (shared left right : ℝ) (s t : BinState K) : ℝ :=
  ∑ u, P shared root u * P left u (s.1, t.1) * P right u (s.2, t.2)

noncomputable def pairTransition {K : ℕ}
    (P : ℝ → BinState K → BinState K → ℝ)
    (root : BinState K) (shared left right : ℝ) (s t : BinState K) : ℝ :=
  pairJoint P root shared left right s t / ∑ v, pairJoint P root shared left right s v

noncomputable def doeblinBound {S : Type} [Fintype S] (M : S → S → ℝ)
    (ρ : ℝ) : Prop :=
  ∀ s t, (∑ u, |M s u - M t u|) / 2 ≤ ρ

noncomputable def stationary {S : Type} [Fintype S] (M : S → S → ℝ)
    (π : S → ℝ) : Prop := ∀ t, ∑ s, π s * M s t = π t

noncomputable def hiddenMean {n : ℕ} {S A : Type} [Fintype A]
    (emit : Fin n → S → S → A → ℝ) (score : Fin n → A → ℝ)
    (i : Fin n) (s t : S) : ℝ := ∑ x, emit i s t x * score i x

def hiddenLeft {n : ℕ} (i : Fin n) : Fin (2*n + 1) := ⟨2*i.val, by omega⟩

def hiddenRight {n : ℕ} (i : Fin n) : Fin (2*n + 1) := ⟨2*i.val+1, by omega⟩

noncomputable def blockMass {n : ℕ} {S A : Type}
    (M : S → S → ℝ) (init : S → ℝ) (emit : Fin n → S → S → A → ℝ)
    (path : Fin (2*n+1) → S) (reads : Fin n → A) : ℝ :=
  init (path 0) *
    (∏ j : Fin (2*n), M (path j.castSucc) (path j.succ)) *
    ∏ i : Fin n, emit i (path (hiddenLeft i)) (path (hiddenRight i)) (reads i)

noncomputable def varianceProxy (R r ρ : ℝ) : ℝ :=
  r^2 + (R * (1 + ρ / (1 - ρ^2)))^2

noncomputable def radius {n : ℕ} (R ρ η : ℝ) (r w : Fin n → ℝ)
    (initialized : Bool) : ℝ :=
  Real.sqrt (Real.log (2 / η) / 2 * ∑ i, (w i)^2 * varianceProxy R (r i) ρ) +
    if initialized then 0 else R * ∑ i, w i * ρ^(2*i.val)

end PairMoments

namespace PairMomentsChallenge

open PairMoments

open scoped BigOperators

theorem threshold_calibration (K : ℕ) (r p : Fin (K + 1) → ℝ)
    (hr : ∀ s, 0 < r s) (hp : ∀ s, 0 < p s ∧ p s < 1)
    (distinct : Function.Injective (fun s => (r s, p s))) :
    ∃ cuts : Fin K → ℕ, StrictMono cuts ∧
      ∃ D, emissionMatrix r p cuts * D = 1 := by
  sorry

theorem conditional_score_unbiased (K : ℕ)
    (E₀ E₁ D₀ D₁ F : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ)
    (left : E₀ * D₀ = 1) (right : E₁ * D₁ = 1) :
    E₀ * observedScore D₀ F D₁ * E₁.transpose = F := by
  sorry

theorem shared_moment_formula (K : ℕ) {Q : BinState K → BinState K → ℝ}
    (P : ℝ → BinState K → BinState K → ℝ) (law : GeneratorLaw Q P)
    (root : BinState K) (f : BinState K → ℝ) (κ shared left right : ℝ)
    (hs : 0 ≤ shared) (hl : 0 ≤ left) (hr : 0 ≤ right)
    (eigen : ∀ s, ∑ z, Q s z * f z = -κ * f s) :
    (∑ s, ∑ t, pairJoint P root shared left right s t * f (s.1,t.1) * f (s.2,t.2)) =
      Real.exp (-κ * (shared + left)) * Real.exp (-κ * (shared + right)) *
        H P root f κ shared := by
  sorry

theorem shared_inverse_modulus {S : Type} [Fintype S] [DecidableEq S]
    (Q : S → S → ℝ) (P : ℝ → S → S → ℝ) (law : GeneratorLaw Q P)
    (symmetric : ∀ s t, Q s t = Q t s)
    (off : ∀ s t, s ≠ t → 0 ≤ Q s t) (rows : ∀ s, ∑ t, Q s t = 0)
    (root : S) (f : S → ℝ) (hroot : f root = 1) (κ : ℝ) (hκ : 0 < κ)
    (eigen : ∀ s, ∑ t, Q s t * f t = -κ * f s)
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
    0 < jumpVariance Q f root ∧
      (v - u) * (jumpVariance Q f root / Fintype.card S) ≤
        H P root f κ v - H P root f κ u := by
  sorry

theorem shared_minorization (K : ℕ) {Q : BinState K → BinState K → ℝ}
    (P : ℝ → BinState K → BinState K → ℝ) (law : GeneratorLaw Q P)
    (root s t : BinState K) (τ shared left right : ℝ)
    (hτ : 0 < τ) (hs : 0 ≤ shared) (hl : τ ≤ left) (hr : τ ≤ right) :
    transitionEnvelope P τ t.1 * transitionEnvelope P τ t.2 ≤
      pairTransition P root shared left right s t := by
  sorry

theorem preferred_proxy_weights {n : ℕ} (V w : Fin n → ℝ)
    (hV : ∀ i, 0 < V i) (hw : ∑ i, w i = 1) :
    (∑ i : Fin n, (V i)⁻¹)⁻¹ ≤ ∑ i, V i * (w i)^2 := by
  sorry

theorem genome_block_tail {n : ℕ} {S A : Type} [Fintype S] [Fintype A]
    (M : S → S → ℝ) (init π : S → ℝ)
    (emit : Fin n → S → S → A → ℝ) (score : Fin n → A → ℝ)
    (R ρ η v : ℝ) (r w : Fin n → ℝ) (initialized : Bool)
    (transition : IsStochastic M) (hinit : IsDistribution init)
    (hπ : IsDistribution π) (hstat : stationary M π)
    (hstart : initialized = true → init = π)
    (hem : ∀ i s t, IsDistribution (emit i s t))
    (hR : 0 ≤ R) (hr : ∀ i, 0 ≤ r i)
    (realrange : ∀ i a b, |score i a - score i b| ≤ r i)
    (latentrange : ∀ i s t u z,
      |hiddenMean emit score i s t - hiddenMean emit score i u z| ≤ R)
    (target : ∀ i, ∑ s, ∑ t, π s * M s t * hiddenMean emit score i s t = v)
    (hρ : 0 ≤ ρ ∧ ρ < 1) (mixing : doeblinBound M ρ)
    (hη : 0 < η ∧ η < 1) (positive : ∀ i, 0 ≤ w i) (normalized : ∑ i, w i = 1) :
    ∑ hidden : (Fin (2*n+1) → S), ∑ reads : (Fin n → A),
      (if |(∑ i, w i * score i (reads i)) - v| > radius R ρ η r w initialized
       then blockMass M init emit hidden reads else 0) ≤ η := by
  sorry

end PairMomentsChallenge
