import PalmRadial.Model

namespace PalmRadialDraft

open scoped BigOperators ENNReal
open MeasureTheory

theorem homogeneous_radial_normalizer
    (d : Nat) (hd : 1 ≤ d) (v sigma power : ℝ)
    (hv : 0 < v) (hs : 0 < sigma) (hp : 0 < power)
    (radial : Measure ℝ) (hzero : radial (Set.Iio 0) = 0)
    (hgrowth : ∀ t : ℝ, 0 ≤ t → radial (Set.Icc 0 t) = ENNReal.ofReal (v * t ^ d)) :
    (∫⁻ r, ENNReal.ofReal (RadialKernel sigma power r) ∂radial) =
      ENNReal.ofReal (StarNormalizer d v sigma power) := by
  sorry

theorem shifted_radial_envelope_mass
    (d : Nat) (hd : 1 ≤ d) (a sigma power : ℝ)
    (ha : 0 ≤ a) (hs : 0 < sigma) (hp : 0 < power) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * Envelope a sigma power r) =
      EnvelopeMass d a sigma power := by
  sorry

theorem envelope_dominates_centered_kernel {T : Type*} [PseudoMetricSpace T]
    (x c star : T) (sigma power : ℝ) (hs : 0 < sigma) (hp : 0 < power) :
    RadialKernel sigma power (dist x c) ≤
      Envelope (dist star c) sigma power (dist star x) := by
  sorry

theorem rejection_density_identity (r a d sigma power : ℝ)
    (h : max (r - a) 0 ≤ d) (hs : 0 < sigma) (hp : 0 < power) :
    RadialKernel sigma power d / Envelope a sigma power r ≤ 1 ∧
      Envelope a sigma power r *
        (RadialKernel sigma power d / Envelope a sigma power r) =
      RadialKernel sigma power d := by
  sorry

theorem quotient_gram_determinant {d : Nat} (w : Fin (d + 1) → ℕ)
    (hw : ∀ i, 0 < w i) :
    (QuotientGram w).det = (∏ i, (w i : ℝ)) / (∑ i, (w i : ℝ)) := by
  sorry

theorem weighted_history_recurrence (n : Nat) (hn : 2 ≤ n) :
    WeightedHistories n =
      (Real.sqrt (n : ℝ) / 2) *
        ∑ a ∈ Finset.Icc 1 (n - 1),
          ((n.choose a * (n - 2).choose (a - 1)) : ℝ) *
            WeightedHistories a * WeightedHistories (n - a) := by
  sorry

theorem unrooted_coordinate_box {X : Type*} (d : X → X → ℝ)
    (hrange : ∀ a b c e, a ≠ b → c ≠ e → d a b - d c e ≤ 1) :
    (∀ i j k l, [i, j, k, l].Nodup →
      (d i k + d j l - (d i j + d k l)) / 2 ≤ 1) ∧
    (∀ i j k a b c, [i, j, k].Nodup → [a, b, c].Nodup →
      |(d i j + d i k - d j k) / 2 -
          (d a b + d a c - d b c) / 2| ≤ 3 / 2) := by
  sorry

end PalmRadialDraft
