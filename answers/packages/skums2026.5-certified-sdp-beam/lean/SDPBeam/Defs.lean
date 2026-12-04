import Mathlib

namespace SDPBeam

open scoped BigOperators

def rowFloor {n : ℕ} (d : Fin (n + 3) → ℝ) : ℝ :=
  d 0 / 2 + (d 1 + d 2) / 4

def originalCherryCost {ι : Type*} [Fintype ι] (other cherry : ℝ)
    (left right weight : ι → ℝ) : ℝ :=
  other + cherry / 2 + ∑ k, (left k * (weight k / 2) + right k * (weight k / 2))

def quotientCherryCost {ι : Type*} [Fintype ι] (other cherry : ℝ)
    (left right weight : ι → ℝ) : ℝ :=
  other + cherry / 2 + ∑ k, ((left k + right k) / 2) * weight k

def certifiedLower (rootFloor upper discarded live : ℝ) : ℝ :=
  max rootFloor (min upper (min discarded live))

end SDPBeam
