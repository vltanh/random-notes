import LevelTwoMarkers.Defs

open LevelTwoMarkers
open scoped BigOperators

namespace LevelTwoMarkersChallenge

theorem projection_preserves_arc_concatenation {L : Type}
    (keep : L → Bool) (a b : List L) :
    projectSide keep (a ++ b) = projectSide keep a ++ projectSide keep b := by
  sorry

theorem omitted_adjacent_swap_is_invisible {L : Type}
    (keep : L → Bool) (before after : List L) (x y : L)
    (missing : keep x = false ∨ keep y = false) :
    projectSide keep (before ++ [x, y] ++ after) =
      projectSide keep (before ++ [y, x] ++ after) := by
  sorry

theorem all_adjacent_comparisons_fix_permutation {n : ℕ}
    (order : Equiv.Perm (Fin n))
    (compare : ∀ i j : Fin n, i.val + 1 = j.val → order i < order j) :
    order = Equiv.refl (Fin n) := by
  sorry

theorem query_cover_requires_pairs {L Q : Type} [DecidableEq L] [Fintype Q]
    (queries : Q → Finset L) (taxa : Finset L) (small : ∀ q, (queries q).card ≤ 4)
    (pairs : ∀ pair ∈ eligiblePairs taxa, ∃ q, pair ∈ eligiblePairs (queries q)) :
    Nat.choose taxa.card 2 ≤ 6 * Fintype.card Q := by
  sorry

end LevelTwoMarkersChallenge
