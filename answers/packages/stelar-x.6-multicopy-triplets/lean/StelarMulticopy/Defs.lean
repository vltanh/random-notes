import Mathlib

namespace StelarMulticopy

open scoped BigOperators

noncomputable def pairMass {S : Type} (species : Finset S) (mass : S → ℝ) : ℝ :=
  (((∑ s ∈ species, mass s) ^ 2) - (∑ s ∈ species, mass s ^ 2)) / 2

noncomputable def differentArmMass {I : Type} [DecidableEq I]
    (arms : Finset I) (i : I) (b d : I → ℝ) : ℝ :=
  ∑ j ∈ arms.erase i, ∑ l ∈ (arms.erase i).erase j, b j * d l

end StelarMulticopy
