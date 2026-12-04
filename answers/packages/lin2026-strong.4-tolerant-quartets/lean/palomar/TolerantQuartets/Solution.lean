import TolerantQuartets

open TolerantQuartets
open scoped BigOperators

namespace TolerantQuartetsChallenge

theorem collision_from_group_cap {G : Type} [Fintype G]
    (sizes : G → ℝ) (n k : ℝ) (hn : 1 < n)
    (hsize : ∀ j, 0 ≤ sizes j ∧ sizes j ≤ k) (htotal : ∑ j, sizes j = n) :
    6 * (∑ j, sizes j * (sizes j - 1)) / (n * (n - 1)) ≤ groupCollisionBound n k := by
  sorry

theorem template_agreement_loss {U : Type} [Fintype U]
    (tree template error : U → ℝ) (xi : ℝ)
    (hxy : ∀ u, 0 ≤ tree u - template u ∧ tree u - template u ≤ error u)
    (mass : averageReward error ≤ xi) :
    averageReward tree - xi ≤ averageReward template ∧
      averageReward template ≤ averageReward tree := by
  sorry

theorem virtual_copy_expectation {X R G : Type} [Fintype X] [Fintype R] [Nonempty R]
    (payoff : Four X → Four G → ℝ) (label : X × R → G) :
    copyValue payoff label =
      averageReward (fun choices : X → R =>
        originalValue payoff (fun x => label (x, choices x))) := by
  sorry

theorem two_noise_level_information (e₂ p₁ p₂ gap : ℝ)
    (he : 0 < e₂) (hgap : 0 < gap) (hp₂ : e₂ ≤ p₂) (hmax : p₂ < 2/3)
    (hord : p₁ ≤ p₂) (hsep : p₂ - p₁ ≤ 3*gap/2) :
    (p₂ - p₁)^2 / (p₂ * (1 - p₂)) ≤ 27 * gap^2 / (4 * e₂) := by
  sorry

end TolerantQuartetsChallenge
