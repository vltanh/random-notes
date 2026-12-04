import InheritanceQuartets.Defs

open InheritanceQuartets
open scoped BigOperators

namespace InheritanceQuartetsChallenge

/-- Averaging preserves the exchangeability equality of discordants. -/
theorem correlated_discordant_equality {I : Type*} [Fintype I]
    (weight : I → ℝ) (component : I → QuartetCF)
    (h : ∀ i, component i 1 = component i 2) :
    mix weight component 1 = mix weight component 2 := by
  sorry

/-- With a true displayed cut, common inheritance keeps strict support. -/
theorem common_inheritance_strict_order {I : Type*} [Fintype I]
    (weight : I → ℝ) (component : I → QuartetCF)
    (hpos : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1)
    (hdom : ∀ i, component i 1 < component i 0)
    (hdis : ∀ i, component i 1 = component i 2) :
    mix weight component 1 = mix weight component 2 ∧
      mix weight component 1 < mix weight component 0 := by
  sorry

/-- A nonuniform two-equal quartet identifies one cut split regardless of sign. -/
theorem sign_free_entry_is_unique (q : QuartetCF) (i j : Fin 3)
    (hi : hasSignFreeSplit q i) (hj : hasSignFreeSplit q j) : i = j := by
  sorry

/-- Positive-length example at each fixed correlation below one. -/
theorem explicit_anomalous_cut (rho : ℝ) (hlo : 0 ≤ rho) (hhi : rho < 1) :
    let x := 1 - (1-rho)/32
    0 < x ∧ x < 1 ∧ cherryCutCF rho x x < 1/3 - (1-rho)/24 := by
  sorry

end InheritanceQuartetsChallenge
