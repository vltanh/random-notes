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
