import Mathlib

/-!
# A geodesic obstruction to split refinement of Algorithm A2

The-Anh Vu-Le directed the work with OpenAI Codex assistance.
This draft leaves the theorem proofs and compilation pending.
-/

namespace CoopSplitRefinement

open scoped BigOperators NNReal

noncomputable section

attribute [local instance] Classical.propDecidable

structure Edge (m : ℕ) where
  tail : ℕ
  head : ℕ
  labels : Finset (Fin m)
  deriving DecidableEq

abbrev Graph (m : ℕ) := List (Edge m)

variable {m : ℕ}

def LabelStep (G : Graph m) (x y : ℕ) (labels : Finset (Fin m)) : Prop :=
  ∃ e ∈ G, e.labels = labels ∧
    ((e.tail = x ∧ e.head = y) ∨ (e.tail = y ∧ e.head = x))

inductive PathWeight (G : Graph m) (w : Fin m → ℝ≥0) : ℕ → ℕ → ℝ≥0 → Prop
  | nil (u : ℕ) : PathWeight G w u u 0
  | cons {u v z : ℕ} {tags : Finset (Fin m)} {cost : ℝ≥0} :
      LabelStep G u v tags → PathWeight G w v z cost →
        PathWeight G w u z ((∑ s ∈ tags, w s) + cost)

def IsDistance (G : Graph m) (w : Fin m → ℝ≥0) (x y : ℕ) (cost : ℝ≥0) : Prop :=
  IsLeast {c | PathWeight G w x y c} cost

def Reach (G : Graph m) (x y : ℕ) : Prop := ∃ c, PathWeight G (fun _ => 1) x y c

def xorLabels (a b : Finset (Fin m)) : Finset (Fin m) := (a \ b) ∪ (b \ a)

def compatible (G : Graph m) (bits : ℕ → Finset (Fin m)) : Prop :=
  ∀ e ∈ G, e.labels = xorLabels (bits e.tail) (bits e.head)

def hamming (w : Fin m → ℝ≥0) (bits : ℕ → Finset (Fin m)) (u v : ℕ) : ℝ≥0 :=
  ∑ s ∈ xorLabels (bits u) (bits v), w s

/-- The split-side Hamming bound used to test the all-vertex geodesic axiom. -/
theorem path_lower_bound (G : Graph m) (w : Fin m → ℝ≥0)
    (bits : ℕ → Finset (Fin m)) (hb : compatible G bits)
    {x y : ℕ} {c : ℝ≥0} (hp : PathWeight G w x y c) :
    hamming w bits x y ≤ c := by
  sorry

def ValidOrders (G : Graph m) (orders : Fin G.length → List (Fin m)) : Prop :=
  ∀ j, (orders j).Nodup ∧ (orders j).toFinset = (G.get j).labels ∧ (orders j) ≠ []

def coreBelow (G : Graph m) (base : ℕ) : Prop :=
  ∀ e ∈ G, e.tail < base ∧ e.head < base

def refined (G : Graph m) (base : ℕ) (orders : Fin G.length → List (Fin m)) : Graph m :=
  (List.finRange G.length).flatMap fun j =>
    let tags := orders j
    let e := G.get j
    let new := (List.range (tags.length - 1)).map fun k => base + (m + 1) * j.val + k
    let pts := e.tail :: (new ++ [e.head])
    (List.zip (List.zip pts pts.tail) tags).map fun ((x, y), s) => ⟨x, y, {s}⟩

/-- The order of the pieces has no effect on distances between core vertices. -/
theorem subdivision_distance (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (w : Fin m → ℝ≥0) (x y : ℕ) (hx : x < base) (hy : y < base) (c : ℝ≥0) :
    IsDistance (refined G base orders) w x y c ↔ IsDistance G w x y c := by
  sorry

def without (G : Graph m) (s : Fin m) : Graph m := G.filter fun e => s ∉ e.labels

/-- Proposition 1, original-side reachability is preserved by the labeled subdivision. -/
theorem subdivision_cut (G : Graph m) (base : ℕ) (hbase : coreBelow G base)
    (orders : Fin G.length → List (Fin m)) (ho : ValidOrders G orders)
    (s : Fin m) (x y : ℕ) (hx : x < base) (hy : y < base) :
    Reach (without (refined G base orders) s) x y ↔ Reach (without G s) x y := by
  sorry

def gapPairs : Fin 6 → ℕ × ℕ := ![(0, 2), (0, 3), (0, 4), (1, 3), (1, 6), (3, 5)]

def originalSide (s : Fin 6) (x : Fin 7) : Prop :=
  (gapPairs s).1 < x.val ∧ x.val ≤ (gapPairs s).2

def target (w : Fin 6 → ℝ≥0) (x y : Fin 7) : ℝ≥0 :=
  ∑ s, if originalSide s x ≠ originalSide s y then w s else 0

/-- Original taxa are 0 through 6, and the partition corners p and q are 7 and 8. -/
def witness : Graph 6 :=
  [⟨0, 7, {2, 1}⟩, ⟨7, 1, {0}⟩, ⟨1, 2, {4, 3}⟩, ⟨2, 3, {0}⟩,
    ⟨3, 8, {3, 1}⟩, ⟨8, 4, {5}⟩, ⟨4, 5, {2}⟩, ⟨5, 6, {5}⟩,
    ⟨6, 0, {4}⟩, ⟨7, 8, {1, 4}⟩, ⟨8, 6, {2}⟩]

def coreBits (v : ℕ) : Finset (Fin 6) :=
  (![∅, {0, 1, 2}, {0, 1, 2, 3, 4}, {1, 2, 3, 4}, {2, 4, 5},
    {4, 5}, {4}, {1, 2}, {2, 4}] : Fin 9 → Finset (Fin 6)) ⟨v % 9, by omega⟩

def endpointWord : Fin 12 → Fin 6 := ![2, 1, 0, 4, 3, 0, 3, 1, 5, 2, 5, 4]

def circularArc (a b x : ℕ) : Prop :=
  if a < b then a < x ∧ x < b else a < x ∨ x < b

def gapSet (s : Fin 6) : Finset ℕ := {(gapPairs s).1, (gapPairs s).2}

def incident (s t : Fin 6) : Prop :=
  ¬ Disjoint (gapSet s) (gapSet t) ∨
    circularArc (gapPairs s).1 (gapPairs s).2 (gapPairs t).1 ≠
      circularArc (gapPairs s).1 (gapPairs s).2 (gapPairs t).2

def slotGap (cuts : Finset (Fin 12)) (x y : Fin 12) : Prop :=
  x ∈ cuts ∧ y ∈ cuts ∧ ∀ z ∈ cuts, ¬ circularArc x.val y.val z.val

def arcHas (x y i : Fin 12) : Prop := i = y ∨ circularArc x.val y.val i.val

def cutAdmissible (cuts : Finset (Fin 12)) : Prop :=
  cuts.Nonempty ∧ ∀ x y, slotGap cuts x y → ∀ i j,
    arcHas x y i → arcHas x y j → incident (endpointWord i) (endpointWord j)

def greedy : List ℕ :=
  ((List.range 12).foldl
    (fun (state : List ℕ × List (Fin 6)) k =>
      let i := k + 2
      let label := endpointWord ⟨i % 12, by omega⟩
      if ∃ j ∈ state.2, ¬ incident j label then
        (state.1 ++ [(i - 1) % 12], [label])
      else (state.1, label :: state.2))
    ([1], [])).1

/-- Theorem 1, legality, minimality, and exact greedy selection. -/
theorem witness_partition :
    cutAdmissible {1, 7, 10} ∧ (∀ cuts, cutAdmissible cuts → 3 ≤ cuts.card) ∧
    greedy = [1, 7, 10] := by
  sorry

/-- Theorem 1, the output realizes all original taxa and misses an interior Hamming distance. -/
theorem witness_distances (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s) :
    compatible witness coreBits ∧
    (∀ i j : Fin 7, IsDistance witness w i.val j.val (target w i j)) ∧
    (∀ e ∈ witness, ∃ i j : Fin 7,
      ¬ IsDistance (witness.filter (· ≠ e)) w i.val j.val (target w i j)) ∧
    hamming w coreBits 7 3 = w 3 + w 4 ∧
    IsDistance witness w 7 3 (w 3 + w 4 + 2 * min (w 0) (w 1)) := by
  sorry

/-- Every allowed subdivision fails the necessary Hamming condition. -/
theorem witness_no_geodesic_subdivision (w : Fin 6 → ℝ≥0) (hw : ∀ s, 0 < w s)
    (orders : Fin witness.length → List (Fin 6)) (ho : ValidOrders witness orders) :
    ¬ IsDistance (refined witness 9 orders) w 7 3 (hamming w coreBits 7 3) := by
  sorry

abbrev Point := ℚ × ℚ

def onSegment (a b p : Point) : Prop :=
  ∃ z : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ p.1 = (1 - z) * a.1 + z * b.1 ∧
    p.2 = (1 - z) * a.2 + z * b.2

def vertices (G : Graph m) : Finset ℕ :=
  (G.flatMap fun e => [e.tail, e.head]).toFinset

def hasPlaneDrawing (G : Graph m) (pos : ℕ → Point) : Prop :=
  (∀ u ∈ vertices G, ∀ v ∈ vertices G, pos u = pos v → u = v) ∧
  (∀ e ∈ G, ∀ v ∈ vertices G, onSegment (pos e.tail) (pos e.head) (pos v) →
    v = e.tail ∨ v = e.head) ∧
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → ∀ z,
    onSegment (pos e.tail) (pos e.head) z → onSegment (pos f.tail) (pos f.head) z →
    ∃ v, (v = e.tail ∨ v = e.head) ∧ (v = f.tail ∨ v = f.head) ∧ pos v = z

def parallelDirections (G : Graph m) (pos : ℕ → Point) (u : Fin m → Point) : Prop :=
  ∀ e ∈ G, ∀ s ∈ e.labels,
    let p := pos e.tail
    let q := pos e.head
    let d := u s
    ∃ sign : ℚ, (sign = 1 ∨ sign = -1) ∧ q.1 - p.1 = sign * d.1 ∧ q.2 - p.2 = sign * d.2

/-- The same witness has a parallel unit-edge planar drawing and the required cut sides. -/
theorem witness_cut_and_drawing :
    ∃ (orders : Fin witness.length → List (Fin 6)) (pos : ℕ → Point) (u : Fin 6 → Point),
      ValidOrders witness orders ∧
      let H := refined witness 9 orders
      hasPlaneDrawing H pos ∧ parallelDirections H pos u ∧
      (∀ s, (u s).1 ^ 2 + (u s).2 ^ 2 = 1) ∧
      (∀ s (i j : Fin 7), Reach (without H s) i.val j.val ↔ originalSide s i = originalSide s j) ∧
      (∀ s v, v ∈ vertices H → ∃ i : Fin 7, Reach (without H s) v i.val) := by
  sorry

end

end CoopSplitRefinement
