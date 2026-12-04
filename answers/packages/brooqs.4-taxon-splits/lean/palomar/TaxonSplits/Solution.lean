module

public import TaxonSplits.Defs

set_option autoImplicit false

@[expose] public section

namespace TaxonSplitsChallenge

open TaxonSplits

theorem tree_expansion {n : ℕ} (hn : 4 ≤ n) (tree : Display n) (hv : ValidDisplay tree) :
    ∀ i j, |TreeF tree i j - FirstOrder tree i j| ≤
      ((n-2).choose 2 : ℝ)/3 * (τ tree)^2 := by
  sorry

theorem mixture_expansion {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    ∀ i j, |MixtureF tree w i j - MixtureLinear tree w i j| ≤ Error tree w := by
  sorry

theorem edge_distance_identity {n : ℕ} (s : Split n) (i j : Fin n) (h : i ≠ j) :
    -coefficient s i j = leafOffset s i + leafOffset s j +
      κ n * (if splitType s i j then 0 else 1) := by
  sorry

theorem isolation_lipschitz {n : ℕ} (P Q : Distance n) (s : Split n)
    (p q E : ℝ) (hE : 0 ≤ E) (hP : IsIndex P s p) (hQ : IsIndex Q s q)
    (herror : ∀ i j, |P i j - Q i j| ≤ E) :
    |p - q| ≤ 2*E := by
  sorry

/-- The circular split isolation identity is supplied by Bandelt--Dress. -/
theorem threshold_support {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(Error tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(Error tree w+r)) :
    ∀ s t, IsIndex (D obs) s t → (c < t ↔ 0 < weight tree w s) := by
  sorry

theorem split_eigenpair {n : ℕ} (s : Split n) :
    Centered (splitVector s) ∧ dot (splitVector s) (splitVector s) = 1 ∧
    (∀ i, mul (coefficient s) (splitVector s) i = splitEigenvalue s * splitVector s i) ∧
    ∀ v, Centered v → dot v (splitVector s) = 0 → dot v (mul (coefficient s) v) ≤ 0 := by
  sorry

theorem spectral_sign {n : ℕ} (s : Split n) (F : Distance n)
    (hF : ∀ i j, F i j = F j i) (θ R : ℝ) (hθ : 0 < θ) (hR : 0 ≤ R)
    (v : Fin n → ℝ) (hv : Leading F v)
    (herror : OperatorError F ((fun i j => base i j) + θ • coefficient s) R)
    (hgap : R < θ * splitEigenvalue s)
    (hmarg : ∀ i, Real.sqrt 2 * R / (θ*splitEigenvalue s - R) < |splitVector s i|) :
    (∀ i, 0 < v i ↔ i ∈ s.val) ∨ (∀ i, 0 < v i ↔ i ∈ opposite s) := by
  sorry

end TaxonSplitsChallenge
