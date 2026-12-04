import StelarMulticopy.Defs

open StelarMulticopy
open scoped BigOperators

namespace StelarMulticopyChallenge

theorem different_species_pair_mass {S : Type} [DecidableEq S]
    (species : Finset S) (mass : S → ℝ) :
    pairMass species mass = (∑ s ∈ species, ∑ t ∈ species.erase s, mass s * mass t) / 2 := by
  sorry

theorem different_arms_outside_pair_arm {I : Type} [DecidableEq I]
    (arms : Finset I) {i : I} (hi : i ∈ arms) (b d : I → ℝ)
    (hOutgroup : (∑ j ∈ arms, d j) = 1) :
    differentArmMass arms i b d =
      ((∑ j ∈ arms, b j) - b i) * (1 - d i) -
        (∑ j ∈ arms.erase i, b j * d j) := by
  sorry

theorem weighted_two_branchpoint_count {W V : Type} [Fintype W] [Fintype V]
    (probability matched : W → ℝ) (contributes : W → V → ℝ)
    (incidence : ∀ w, (∑ v, contributes w v) = 2 * matched w) :
    (∑ v, ∑ w, probability w * contributes w v) / 2 =
      ∑ w, probability w * matched w := by
  sorry

theorem modal_orientation_sum {Q O : Type} [Fintype Q]
    (support : Q → O → ℝ) (truth candidate : Q → O)
    (modes : ∀ q, ∀ o, o ≠ truth q → support q o < support q (truth q))
    (disagree : ∃ q, candidate q ≠ truth q) :
    (∑ q, support q (candidate q)) < ∑ q, support q (truth q) := by
  sorry

end StelarMulticopyChallenge
