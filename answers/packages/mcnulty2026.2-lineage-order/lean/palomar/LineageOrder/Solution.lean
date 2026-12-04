import LineageOrder.Model

namespace LineageOrderDraft

open Finset
open scoped BigOperators

theorem coupled_mean_strict {Sample : Type*} [Fintype Sample]
    (weight smallLoad largeLoad : Sample → ℝ)
    (weight_nonnegative : ∀ point, 0 ≤ weight point)
    (ordered : ∀ point, smallLoad point ≤ largeLoad point)
    (strict : ∃ point, 0 < weight point ∧ smallLoad point < largeLoad point) :
    weightedSurvival weight largeLoad < weightedSurvival weight smallLoad := by
  sorry

theorem branch_death_rate (m : ℕ) :
    rate (m + 1) = rate m + m := by
  sorry

theorem killed_ratio_telescopes (m s : ℕ) (positive : 1 ≤ s) (ordered : s ≤ m) :
    (∏ r ∈ Icc (s + 1) m, (rate r : ℝ) / rate (r + 1)) =
      ((s : ℝ) * (s + 1)) / ((m : ℝ) * (m + 1)) := by
  sorry

theorem upper_exposure_increments (n : ℕ) (positive : 1 ≤ n) :
    fullExposure (n + 1) = fullExposure n + upperExposure n := by
  sorry

theorem highest_tail_strict (i j : ℕ) (hi : 1 ≤ i) (hj : i < j)
    (q : ℝ) (hq : 0 < q) (hsmall : q < 1) :
    q ^ (fullExposure i + fullExposure (j + 1)) <
      q ^ (fullExposure (i + 1) + fullExposure j) := by
  sorry

theorem tail_nonnegative_of_exposure {Left Right : Type*}
    [Fintype Left] [Fintype Right]
    (wl : Left → ℝ) (wr : Right → ℝ)
    (cl : Left → ℕ) (cr : Right → ℕ)
    (ll : Left → ℝ) (lr : Right → ℝ)
    (i j r : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (hwl : ∀ a, 0 ≤ wl a) (hwr : ∀ b, 0 ≤ wr b)
    (hlcount : ∀ a, cl a ≤ i) (hrcount : ∀ b, 1 ≤ cr b)
    (hleft : ∀ a, ll a ≤ (upperExposure i : ℝ) * t)
    (hright : ∀ b, (lowerExposure j (cr b) : ℝ) * t ≤ lr b)
    (exposureEnough : upperExposure i ≤ lowerExposure j (max 1 (r - 1 - i))) :
    0 ≤ weightedTailGain wl wr cl cr ll lr r := by
  sorry

theorem tail_gain_is_insertion_convolution
    (fi fj hi hj : ℕ → ℝ) (r cap : ℕ) (hr : 1 ≤ r) (hc : r ≤ cap)
    (last : convolution hi fj cap = convolution fi hj cap) :
    (∑ s ∈ Icc r cap, convolution (insertMass fi hi) fj s -
      convolution fi (insertMass fj hj) s) =
        convolution hi fj (r - 1) - convolution fi hj (r - 1) := by
  sorry

theorem bernstein_certificate (coeff : ℕ → ℝ) (degree removeZero removeOne : ℕ)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (weights : ∀ h ≤ degree, 0 ≤ bernsteinWeight coeff degree h) :
    0 ≤ q ^ removeZero * (1 - q) ^ removeOne *
      (∑ a ∈ range (degree + 1), coeff a * q ^ a) := by
  sorry

theorem insertion_mass_recursion (q : ℝ) (n count : ℕ)
    (hn : 1 ≤ n) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ordinaryMass q (n + 1) count =
      insertMass (ordinaryMass q n) (tagSurvivalMass q n) count := by
  sorry

theorem finite_all_tail_certificate (q : ℝ) (i j : ℕ)
    (hi : 1 ≤ i) (hj : i < j) (small : i + j + 1 ≤ 25)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (threshold : ℕ) :
    (∑ s ∈ Icc threshold (i + j + 1),
      convolution (ordinaryMass q i) (ordinaryMass q (j + 1)) s) ≤
    ∑ s ∈ Icc threshold (i + j + 1),
      convolution (ordinaryMass q (i + 1)) (ordinaryMass q j) s := by
  sorry

theorem conditional_insertion_obstruction :
    let q : ℝ := 1 / 2
    tagSurvivalMass q 4 4 / ordinaryMass q 4 4 = 1 / 128 ∧
      tagSurvivalMass q 5 4 / ordinaryMass q 5 4 = 191 / 24256 ∧
        (1 / 128 : ℝ) < 191 / 24256 := by
  sorry

end LineageOrderDraft
