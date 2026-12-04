import Mathlib

namespace SideMarkers

/-- Ordered labels on edge sides after the generator has been aligned. -/
abbrev Decoration (S L : Type*) := S → List L

def restrictWord {L : Type*} [DecidableEq L] (labels : Finset L)
    (word : List L) : List L :=
  word.filter fun x => decide (x ∈ labels)

/-- The bound from one marker per generator side and one possible extra. -/
def markerBound (level : ℕ) : ℕ := max 3 ((4 * level - 3) + level + 1)

end SideMarkers
