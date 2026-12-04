import SideMarkers.Defs

namespace SideMarkers

/-- Lemma 2. Once an undirected component is rooted at a preserved reticulation,
    an edge with different endpoint depths cannot have its ends exchanged. -/
theorem rooted_edge_cannot_be_reversed {V : Type*} (depth : V → ℕ)
    (automorphism : V ≃ V) (u v : V)
    (hpreserved : ∀ w, depth (automorphism w) = depth w)
    (hadjacent : depth u + 1 = depth v) :
    ¬ (automorphism u = v ∧ automorphism v = u) := by
  sorry

/-- Lemma 2. Cycle rank and indegrees leave exactly one forest component
    without a reticulation after the one-reticulation components are removed. -/
theorem one_reticulation_free_component (vertices undirectedEdges components r : ℕ)
    (hcycle : undirectedEdges + 2 * r + 1 = vertices + r)
    (hforest : undirectedEdges + components = vertices) :
    components = r + 1 := by
  sorry

/-- Lemma 3. Distinct order of the two center markers obstructs reversal. -/
theorem two_markers_fix_direction {L : Type*} (a b : L) (hne : a ≠ b) :
    ([a, b] : List L).reverse ≠ [a, b] := by
  sorry

/-- Lemma 3. A marker bound plus two comparison leaves fits arity 5r. -/
theorem marker_budget (r : ℕ) (hr : 2 ≤ r) :
    markerBound r + 2 ≤ 5 * r := by
  sorry

/-- Lemma 3. Singleton membership and pair order determine a word without
    repetitions. The fixed markers can stay present in every comparison. -/
theorem word_decoded_from_extensions {L : Type*} [DecidableEq L]
    (labels markers : Finset L) (left right : List L)
    (hleft : left.Nodup) (hright : right.Nodup)
    (leftIn : ∀ x ∈ left, x ∈ labels) (rightIn : ∀ x ∈ right, x ∈ labels)
    (hquery : ∀ extras : Finset L, extras ⊆ labels → extras.card ≤ 2 →
      restrictWord (markers ∪ extras) left = restrictWord (markers ∪ extras) right) :
    left = right := by
  sorry

/-- Lemma 3. After compatible alignment, a single family of anchor extensions
    recovers the entire side decoration. -/
theorem decoration_decoded_from_extensions {S L : Type*} [DecidableEq L]
    (labels markers : Finset L) (left right : Decoration S L)
    (hleft : ∀ s, (left s).Nodup) (hright : ∀ s, (right s).Nodup)
    (leftIn : ∀ s x, x ∈ left s → x ∈ labels)
    (rightIn : ∀ s x, x ∈ right s → x ∈ labels)
    (hquery : ∀ s (extras : Finset L), extras ⊆ labels → extras.card ≤ 2 →
      restrictWord (markers ∪ extras) (left s) = restrictWord (markers ∪ extras) (right s)) :
    left = right := by
  sorry

end SideMarkers
