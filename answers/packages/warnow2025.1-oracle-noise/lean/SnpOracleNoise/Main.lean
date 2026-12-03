module

public import SnpOracleNoise.Defs

public section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

namespace SnpOracleNoise

/-- Lemma 1, for equal raw laws the per-pattern acceptance intervals intersect exactly at this margin. -/
theorem acceptance_overlap {t u eta : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (he₀ : 0 ≤ eta) (he₁ : eta ≤ 1) :
    (∃ f g : ℝ, 0 ≤ f ∧ f ≤ eta ∧ 0 ≤ g ∧ g ≤ eta ∧
      t+f*(1-t) = u+g*(1-u)) ↔ |t-u| ≤ eta * (1-min t u) := by
  sorry

/-- Conditional genuine-SNP masses in the positive reset-matrix example of Theorem 2. -/
theorem reset_probabilities (alternate : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (x : Pattern) :
    rawMass alternate tau 0 x = 1/(4:ℝ)^4 ∧
      conditionalSnp alternate tau 0 x =
        if solo x then (1-3*tau/4)^2/4
        else if internalPattern alternate x then distinguishingMass tau else 0 := by
  sorry

/-- Theorem 2, the exact false-positive cap for equality of the full observation laws. -/
theorem exact_cap (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₀ : 0 ≤ eta) (he₁ : eta ≤ 1) :
    (∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
      observedMass false tau 0 f = observedMass true tau 0 g) ↔
      distinguishingMass tau ≤ eta := by
  sorry

/-- Theorem 2, no positive cap excludes indistinguishable topologies. -/
theorem arbitrarily_small_noise (eta : ℝ) (he : 0 < eta) :
    ∃ tau : ℝ, 0 < tau ∧ tau ≤ 1/2 ∧
      admissibleOracle eta (resetFalse false tau) ∧
      admissibleOracle eta (resetFalse true tau) ∧
      observedMass false tau 0 (resetFalse false tau) =
        observedMass true tau 0 (resetFalse true tau) := by
  sorry

/-- The reset example attains equality of required signal mass and total false mass. -/
theorem sharp_margin (alternate : Bool) (tau : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2) :
    let a := 12 / (4 : ℝ)^4 * distinguishingMass tau
    (∑ x : Pattern, if internalPattern alternate x then genuineMass alternate tau 0 x else 0) = a ∧
    (∑ x : Pattern, observedMass alternate tau 0 (resetFalse alternate tau) (x, true) -
      genuineMass alternate tau 0 x) = a := by
  sorry

/-- Theorem 3, the joint laws of the two finite-branch alternatives are close. -/
theorem finite_branch_pair (tau eta : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (he₁ : eta ≤ 1) (he : distinguishingMass tau < eta) :
    ∃ lambda₀ : ℝ, 0 < lambda₀ ∧ lambda₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → lambda < lambda₀ →
        ∃ f g : Pattern → ℝ, admissibleOracle eta f ∧ admissibleOracle eta g ∧
          tv (observedMass false tau lambda f) (observedMass true tau lambda g) ≤ 6*lambda^2 := by
  sorry

/-- The testing implication used in Theorems 2 and 3, including tests that randomize. -/
theorem testing_bound {k : ℕ} {p q : Observation → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (test : (Fin k → Observation) → Bool → ℝ) (htest : randomizedTest test) :
    max 0 (1 - k*tv p q) / 2 ≤ max (testError false p test) (testError true q test) := by
  sorry

/-- Theorem 4, concentration for frequency filtering with a pooled false-positive mass. -/
theorem recover_filter {U : Type} [Fintype U] [DecidableEq U] (k : ℕ) (hk : 0 < k)
    (law : SplitOutcome U → ℝ) (S : Finset U) (a b : ℝ) (hgap : b < a)
    (hnonnegative : ∀ x, 0 ≤ law x) (hnorm : ∑ x, law x = 1)
    (htrue : ∀ s ∈ S, a ≤ law (some (true, s)))
    (hout : ∀ s ∉ S, law (some (true, s)) = 0)
    (hfalse : allFalseMass law ≤ b) :
    failureMass k law S ((a+b)/2) ≤ (S.card+1 : ℝ) *
      Real.exp (-((k : ℝ)*(a-b)^2)/2) := by
  sorry

/-- The two-hit bound in Corollary 5. Each pair event is bounded using sequential exposure. -/
theorem two_change_bound {D : ℕ} (mu : ℝ) (w : (Fin D → Bool) → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hpair : ∀ i j : Fin D, i < j →
      (∑ x : Fin D → Bool, if x i = true ∧ x j = true then w x else 0) ≤ mu^2) :
    (∑ x : Fin D → Bool,
      if 2 ≤ (Finset.univ.filter (fun i => x i = true)).card then w x else 0) ≤
      (Nat.choose D 2 : ℝ) * mu^2 := by
  sorry

end SnpOracleNoise
