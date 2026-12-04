module

public import SparsePPS.Defs

set_option autoImplicit false

@[expose] public section

namespace SparsePPSChallenge

open SparsePPS

/-- Fractional and integer native programs have the same thresholds as the upper reduction. -/
theorem exact_elimination (N : Network) (hN : Valid N) (integer : Bool) (c : ℚ) :
    (∃ a, NativeFeasible N integer a ∧ NativeCost N a ≤ c) ↔
    (∃ p, ReducedFeasible N integer p ∧ ReducedCost N p ≤ c) := by
  sorry

theorem half_integral_optimum (N : Network) (hN : Valid N) :
    ∃ p, ReducedFeasible N false p ∧
      (∀ v ∈ upper N, p v = 0 ∨ p v = (1/2 : ℚ) ∨ p v = 1) ∧
      (∀ q, ReducedFeasible N false q → ReducedCost N p ≤ ReducedCost N q) := by
  sorry

theorem additive_bound (N : Network) (hN : Valid N) (f l i : ℚ)
    (hF : FitchMinimum N f) (hL : NativeMinimum N false l) (hI : NativeMinimum N true i) :
    f ≤ l ∧ l ≤ i ∧ i ≤ f + ((hybrids N).card : ℚ) := by
  sorry

theorem one_hybrid_sharp : NativeMinimum sharp false 2 ∧ NativeMinimum sharp true 3 := by
  sorry

/-- Conditional lost-leaf and reciprocal-score inequalities yield the two mean bounds. -/
theorem average_transfer (prior : FiniteLaw) (draw : ℕ → FiniteLaw)
    (height : ℕ → ℚ) (good : ℕ → ℕ → Bool) (i l a : ℕ → ℕ → ℚ)
    (n r : ℚ) (hn : 0 < n) (hr : 0 ≤ r) (hh : ∀ t ∈ prior.support, 0 ≤ height t)
    (hBad : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then 0 else 1) ≤ 80 * r * height t / n)
    (hRec : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then (max 1 (i t k))⁻¹ else 0) ≤ 16 / n)
    (hScore : ∀ t ∈ prior.support, ∀ k ∈ (draw t).support,
      (i t k = 0 ∨ 1 ≤ i t k) ∧ 0 ≤ l t k ∧ l t k ≤ i t k ∧
      i t k ≤ a t k ∧ a t k ≤ 2 * i t k ∧ i t k - l t k ≤ r ∧
      a t k - i t k ≤ r * (8 * height t + 28)) :
    mean prior (fun t => mean (draw t) (fun k => relative (i t k - l t k) (i t k))) ≤
      (16 * r + 80 * r * mean prior height) / n ∧
    mean prior (fun t => mean (draw t) (fun k => relative (a t k - i t k) (i t k))) ≤
      (16 * r * (8 * mean prior height + 28) + 80 * r * mean prior height) / n := by
  sorry

end SparsePPSChallenge
