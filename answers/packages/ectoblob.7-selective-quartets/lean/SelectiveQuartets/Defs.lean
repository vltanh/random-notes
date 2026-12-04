import Mathlib

open scoped BigOperators
noncomputable section
namespace SelectiveQuartets
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def priority (j guide : Fin 3) : ℕ := if j < guide then 1 else 0

def selects (x : Fin 3 → ℕ) (g : Fin 3) : Prop :=
  ∀ other, x other + priority other g ≤ x g

def fairTail {A : Type*} [Fintype A] (ν : A → ℝ) (stat : A → ℝ)
    (retained : Finset A) (x : A) : ℝ :=
  (∑ z ∈ retained.filter (fun y => stat x ≤ stat y), ν z) /
    (∑ z ∈ retained, ν z)

def orderedMass (n r : ℕ) (major acceptance : ℝ) : ℝ :=
  (n.choose r : ℝ) * major ^ r * (1 - major) ^ (n - r) * acceptance

def scoreSlice {d : ℕ} (margin slope : Fin d → ℝ) (seen proposed : ℝ) : Prop :=
  ∀ j, 0 ≤ margin j + (proposed - seen) * slope j

def scoreBounds {d : ℕ} (margin slope : Fin d → ℝ) (seen proposed : ℝ) : Prop :=
  (∀ j, 0 < slope j → seen - margin j / slope j ≤ proposed) ∧
  (∀ j, slope j < 0 → proposed ≤ seen - margin j / slope j) ∧
  (∀ j, slope j = 0 → 0 ≤ margin j)

def witnessCoefficients : Fin 15 → Fin 3 → ℕ :=
  ![![3,0,1], ![3,1,3], ![5,1,1], ![1,5,1], ![1,3,1],
    ![3,3,0], ![1,0,3], ![0,1,3], ![1,1,5], ![1,1,1],
    ![0,3,1], ![1,1,0], ![3,1,1], ![1,3,3], ![1,1,1]]

def witnessScore (x y : ℕ) (g : Fin 15) : ℕ :=
  witnessCoefficients g 0 * x + witnessCoefficients g 1 * y +
    witnessCoefficients g 2 * (12 - x - y)

def witnessGuide (x y : ℕ) : Prop :=
  ∀ g : Fin 15,
    witnessScore x y g + (if g < 1 then 1 else 0) ≤ witnessScore x y 1

def witnessWeight (x y : ℕ) : ℕ :=
  (12 : ℕ).choose x * (12 - x).choose y * 4 ^ x

def equalityRejectsAtFivePercent (x y : ℕ) : Prop :=
  40 * (∑ k ∈ Finset.range (min y (12 - x - y) + 1), (12 - x).choose k) ≤ 2 ^ (12 - x)

end SelectiveQuartets
