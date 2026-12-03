module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SnpOracleNoise

abbrev Nucleotide := Fin 4
abbrev Pattern := Fin 4 → Nucleotide
abbrev Observation := Pattern × Bool

/-- At u = 1 every row is uniform; below 1 the fidelity is 1-u. -/
def kernel (u : ℝ) (a b : Nucleotide) : ℝ :=
  if a = b then 1 - 3*u/4 else u/4

def leftSide (alternate : Bool) (i : Fin 4) : Prop :=
  i.val = 0 ∨ i.val = (if alternate then 2 else 1)

def parent (alternate : Bool) (a b : Nucleotide) (i : Fin 4) : Nucleotide :=
  if leftSide alternate i then a else b

/-- The nodes with states r, a and b are the root and the two cherry parents. -/
noncomputable def history (alternate : Bool) (tau lambda : ℝ)
    (r a b : Nucleotide) (x : Pattern) : ℝ :=
  (1/4 : ℝ) * kernel tau r a * kernel tau r b *
    ∏ i : Fin 4, kernel (1-lambda) (parent alternate a b i) (x i)

def changes (alternate : Bool) (r a b : Nucleotide) (x : Pattern) : ℕ :=
  (if r = a then 0 else 1) + (if r = b then 0 else 1) +
    (Finset.univ.filter (fun i => parent alternate a b i ≠ x i)).card

noncomputable def rawMass (alternate : Bool) (tau lambda : ℝ) (x : Pattern) : ℝ :=
  ∑ r, ∑ a, ∑ b, history alternate tau lambda r a b x

noncomputable def genuineMass (alternate : Bool) (tau lambda : ℝ) (x : Pattern) : ℝ :=
  ∑ r, ∑ a, ∑ b, if changes alternate r a b x = 1 then
    history alternate tau lambda r a b x else 0

noncomputable def conditionalSnp (alternate : Bool) (tau lambda : ℝ) (x : Pattern) : ℝ :=
  genuineMass alternate tau lambda x / rawMass alternate tau lambda x

def solo (x : Pattern) : Prop :=
  ∃ i : Fin 4, ∃ c : Nucleotide, x i ≠ c ∧ ∀ j : Fin 4, j ≠ i → x j = c

def internalPattern (alternate : Bool) (x : Pattern) : Prop :=
  ∀ i j : Fin 4, x i = x j ↔ (leftSide alternate i ↔ leftSide alternate j)

def distinguishingMass (tau : ℝ) : ℝ := tau * (1 - 3*tau/4) / 8

noncomputable def resetFalse (alternate : Bool) (tau : ℝ) (x : Pattern) : ℝ := by
  classical
  exact if internalPattern (!alternate) x then distinguishingMass tau else 0

def admissibleOracle (eta : ℝ) (falseAcceptance : Pattern → ℝ) : Prop :=
  ∀ x, 0 ≤ falseAcceptance x ∧ falseAcceptance x ≤ eta

/-- Genuine SNP histories are always accepted. The oracle rate applies only to other histories. -/
noncomputable def observedMass (alternate : Bool) (tau lambda : ℝ)
    (falseAcceptance : Pattern → ℝ) (z : Observation) : ℝ :=
  let raw := rawMass alternate tau lambda z.1
  let genuine := genuineMass alternate tau lambda z.1
  let accepted := genuine + falseAcceptance z.1 * (raw - genuine)
  if z.2 then accepted else raw - accepted

noncomputable def tv {U : Type} [Fintype U] (p q : U → ℝ) : ℝ :=
  (∑ z, |p z - q z|) / 2

noncomputable def iidMass {U : Type} (p : U → ℝ) {k : ℕ} (sample : Fin k → U) : ℝ :=
  ∏ i, p (sample i)

def randomizedTest {U : Type} (test : U → Bool → ℝ) : Prop :=
  ∀ z, 0 ≤ test z false ∧ 0 ≤ test z true ∧ test z false + test z true = 1

noncomputable def testError {k : ℕ} (alternate : Bool) (law : Observation → ℝ)
    (test : (Fin k → Observation) → Bool → ℝ) : ℝ :=
  1 - ∑ sample, iidMass law sample * test sample alternate

/-- The hidden marker true denotes genuine acceptance. A false-positive event is marked false. -/
abbrev SplitOutcome (U : Type) := Option (Bool × U)

def acceptedSplit {U : Type} (z : SplitOutcome U) : Option U :=
  z.map Prod.snd

noncomputable def splitFrequency {U : Type} [DecidableEq U] {k : ℕ}
    (sample : Fin k → SplitOutcome U) (s : U) : ℝ :=
  ((Finset.univ.filter (fun i => acceptedSplit (sample i) = some s)).card : ℝ) / k

noncomputable def chosenSplits {U : Type} [Fintype U] [DecidableEq U] {k : ℕ}
    (sample : Fin k → SplitOutcome U) (threshold : ℝ) : Finset U := by
  classical
  exact Finset.univ.filter (fun s => threshold ≤ splitFrequency sample s)

noncomputable def failureMass {U : Type} [Fintype U] [DecidableEq U] (k : ℕ)
    (law : SplitOutcome U → ℝ) (S : Finset U) (threshold : ℝ) : ℝ := by
  classical
  exact ∑ sample : Fin k → SplitOutcome U,
    if chosenSplits sample threshold = S then 0 else iidMass law sample

noncomputable def allFalseMass {U : Type} [Fintype U] (law : SplitOutcome U → ℝ) : ℝ :=
  ∑ s, law (some (false, s))

noncomputable def rareSignal (w rho mu beta : ℝ) (D : ℕ) : ℝ :=
  (1-beta)*w*rho*(1-mu)^(D-1)

noncomputable def rareFalse (eta mu : ℝ) (D : ℕ) : ℝ :=
  eta * (Nat.choose D 2 : ℝ) * mu^2

end SnpOracleNoise

namespace SnpOracleNoiseChallenge

attribute [local instance] Classical.propDecidable

open SnpOracleNoise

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

end SnpOracleNoiseChallenge
