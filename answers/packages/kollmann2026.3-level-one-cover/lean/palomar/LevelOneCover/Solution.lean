module

public import LevelOneCover.Defs

set_option autoImplicit false

@[expose] public section

namespace LevelOneCoverChallenge

open LevelOneCover

theorem tree_common_survivor (N T : Network) (htree : N.Tree) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  sorry

theorem level_one_orchard (N : Network) (hlevel : LevelOne N) :
    ∃ S, MinimalReduction N S := by
  sorry

theorem long_shortcut_obstructs_triple (N : Network) (hlevel : LevelOne N)
    (hbad : LongShortcut N) :
    ∃ T : Network, N.Displays T ∧ T.leaves.card = 3 ∧ ¬CommonMinimal N T := by
  sorry

theorem short_galls_common_survivor (N T : Network) (hlevel : LevelOne N)
    (hgood : ¬LongShortcut N) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  sorry

theorem level_one_finite_cover (N : Network) (hlevel : LevelOne N) :
    (FiniteCover N ↔ ¬LongShortcut N) ∧ (TripleCover N ↔ FiniteCover N) := by
  sorry

end LevelOneCoverChallenge
