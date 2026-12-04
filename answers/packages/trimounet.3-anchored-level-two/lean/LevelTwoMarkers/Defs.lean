import Mathlib

namespace LevelTwoMarkers

def projectSide {L : Type} (keep : L → Bool) (side : List L) : List L :=
  side.filter keep

def eligiblePairs {L : Type} [DecidableEq L] (query : Finset L) : Finset (Finset L) :=
  query.powersetCard 2

end LevelTwoMarkers
