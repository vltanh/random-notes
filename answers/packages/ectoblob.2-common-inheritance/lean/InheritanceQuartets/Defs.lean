import Mathlib

namespace InheritanceQuartets

open scoped BigOperators

abbrev QuartetCF := Fin 3 → ℝ

def mix {I : Type*} [Fintype I] (weight : I → ℝ) (component : I → QuartetCF) : QuartetCF :=
  fun j => ∑ i, weight i * component i j

def hasSignFreeSplit (q : QuartetCF) (split : Fin 3) : Prop :=
  ∃ j k : Fin 3, j ≠ k ∧ j ≠ split ∧ k ≠ split ∧ q j = q k ∧ q split ≠ q j

/-- Ané et al. Example 1 with equal inheritance and opposite attenuation 1/2. -/
def cherryCutCF (rho x y : ℝ) : ℝ :=
  1-x + x * ((1-rho)/12 + (1-(1-rho)/2)*(1-2*y/3))

end InheritanceQuartets
