module

public import MultisetPPS.Defs

set_option autoImplicit false

@[expose] public section

namespace MultisetPPSChallenge

open MultisetPPS

/-- Bounded integer transport and parental realizations have the same feasible cost thresholds. -/
theorem exact_transport (P : Problem) (hP : Valid P) (c : ℚ) :
    (∃ T, Realizes P T ∧ RealizationCost P T ≤ c) ↔
      (∃ F, Legal P F ∧ TransportCost P F ≤ c) := by
  sorry

/-- Hamming scores permit distinct copies with state-membership requirements. -/
theorem hamming_distinct (P : Problem) (hP : Valid P)
    (hRequired : ∀ v ∈ P.network.vertices, ∀ s ∈ P.states, P.required v s ≤ 1)
    (hHamming : ∀ e ∈ P.network.arcs, ∀ a ∈ P.states, ∀ b ∈ P.states,
      P.cost e a b = if a = b then 0 else 1)
    (T : Realization) (hT : Realizes P T) :
    ∃ U, Realizes P U ∧ Distinct P U ∧ RealizationCost P U ≤ RealizationCost P T := by
  sorry

theorem uniform_star_example :
    Minimum starProblem false 4 ∧ Minimum starProblem true 5 := by
  sorry

theorem weighted_diamond_example (heavy : ℚ) (h : 1 < heavy) :
    Minimum (weightedProblem heavy) false 1 ∧ Minimum (weightedProblem heavy) true heavy := by
  sorry

end MultisetPPSChallenge
