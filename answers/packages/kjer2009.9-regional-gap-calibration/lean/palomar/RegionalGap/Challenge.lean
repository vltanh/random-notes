import RegionalGap.Main

open scoped BigOperators

namespace RegionalGap

theorem unpaired_total (u v : ℕ) :
    u + v = absDifference u v + 2 * min u v := by
  sorry

theorem geometric_factorization (q : ℝ) (u v : ℕ) (hq : 0 ≤ q) (h1 : q < 1) :
    geometricMass q u * geometricMass q v =
      differenceMass q (absDifference u v) * geometricMass (q^2) (min u v) := by
  sorry

theorem fit_equation (m : ℝ) (hm : 0 ≤ m) :
    0 ≤ rawFit m ∧ rawFit m < 1 ∧ 2 * rawFit m = m * (1 - (rawFit m)^2) := by
  sorry

theorem fit_monotone (lo hi m n : ℝ) (hm : 0 ≤ m) (hmn : m ≤ n) :
    clampedFit lo hi m ≤ clampedFit lo hi n := by
  sorry

theorem optimum_gap_monotone (base₁ base₂ gap₁ gap₂ lambda₁ lambda₂ : ℝ)
    (hλ : lambda₂ < lambda₁)
    (h₁ : cost base₁ gap₁ lambda₁ ≤ cost base₂ gap₂ lambda₁)
    (h₂ : cost base₂ gap₂ lambda₂ ≤ cost base₁ gap₁ lambda₂) : gap₁ ≤ gap₂ := by
  sorry

theorem glue_center_projections {k : ℕ} {α : Type} (center : Fin k)
    (rows : Fin k → List α) (P : Fin k → PairAlignment α)
    (hP : ∀ i, i ≠ center → pairValid (P i) (rows center) (rows i)) :
    ∃ A : Alignment k α, (∀ i, ungapped A i = rows i) ∧
      (∀ i, i ≠ center → projection A center i = P i) ∧
      (∀ C ∈ A, ∃ i, C i ≠ none) := by
  sorry

theorem conservative_rank_count {n : ℕ} (score : Fin n → ℤ) (k : ℕ) :
    (Finset.univ.filter (fun i => upperRank score i ≤ k)).card ≤ k := by
  sorry

end RegionalGap
