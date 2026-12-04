module

public import PairMoments.Defs

set_option autoImplicit false

@[expose] public section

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
