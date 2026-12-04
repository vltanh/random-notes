import Mathlib

/-!
# Algorithm A2 can realize a circular split metric with excess faces

The-Anh Vu-Le directed the work with OpenAI Codex assistance.
This draft leaves the theorem proofs and compilation pending.
-/

namespace CoopFaceExcess

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev Vertex := ℕ

structure Edge where
  left : Vertex
  right : Vertex
  weight : ℕ
  deriving DecidableEq

abbrev Graph := List Edge

def vertices (G : Graph) : Finset Vertex :=
  (G.flatMap fun e => [e.left, e.right]).toFinset

def Link (G : Graph) (x y : Vertex) (w : ℕ) : Prop :=
  ∃ e ∈ G, e.weight = w ∧
    ((e.left = x ∧ e.right = y) ∨ (e.left = y ∧ e.right = x))

inductive WalkWeight (G : Graph) : Vertex → Vertex → ℕ → Prop
  | nil (x : Vertex) : WalkWeight G x x 0
  | cons {x y z : Vertex} {w w' : ℕ} :
      Link G x y w → WalkWeight G y z w' → WalkWeight G x z (w + w')

def IsDistance (G : Graph) (x y : Vertex) (w : ℕ) : Prop :=
  IsLeast {l | WalkWeight G x y l} w

def faceCount (G : Graph) : ℕ := G.length + 1 - (vertices G).card

def splitGaps : Fin 12 → ℕ × ℕ :=
  ![(0, 5), (0, 7), (1, 3), (1, 4), (1, 5), (2, 4),
    (2, 5), (2, 6), (3, 6), (3, 7), (5, 7), (5, 8)]

def splitWeights : Fin 12 → ℕ := ![3, 11, 11, 1, 6, 5, 6, 1, 5, 6, 1, 6]

def originalSide (i : Fin 12) (x : Fin 9) : Prop :=
  (splitGaps i).1 < x.val ∧ x.val ≤ (splitGaps i).2

def metric (x y : Fin 9) : ℕ :=
  ∑ i, if originalSide i x ≠ originalSide i y then splitWeights i else 0

def onArc (x y z : ℕ) : Prop :=
  if x < y then x < z ∧ z < y else x < z ∨ z < y

def gapSet (i : Fin 12) : Finset ℕ := {(splitGaps i).1, (splitGaps i).2}

def Cross (i j : Fin 12) : Prop :=
  Disjoint (gapSet i) (gapSet j) ∧
  onArc (splitGaps i).1 (splitGaps i).2 (splitGaps j).1 ≠
    onArc (splitGaps i).1 (splitGaps i).2 (splitGaps j).2

def Incident (i j : Fin 12) : Prop := Cross i j ∨ ¬ Disjoint (gapSet i) (gapSet j)

def endpointPositions : Fin 12 → ℕ × ℕ :=
  ![(4, 42), (2, 60), (12, 24), (10, 34), (8, 40), (20, 32),
    (18, 38), (16, 52), (28, 50), (26, 58), (46, 56), (44, 64)]

def endpoints (i : Fin 12) : Finset ℕ :=
  {(endpointPositions i).1, (endpointPositions i).2}

def extendedSide (i : Fin 12) (x : ℕ) : Prop :=
  onArc (endpointPositions i).1 (endpointPositions i).2 x

def extendedMetric (x y : ℕ) : ℕ :=
  ∑ i, if extendedSide i x ≠ extendedSide i y then splitWeights i else 0

def partition : Finset ℕ := {6, 17, 39, 59}

def consecutive (Q : Finset ℕ) (l r : ℕ) : Prop :=
  l ∈ Q ∧ r ∈ Q ∧ ∀ x ∈ Q, ¬ onArc l r x

def admissible (Q : Finset ℕ) : Prop :=
  Q.Nonempty ∧
  (∀ x ∈ Q, x < 66 ∧ ∀ i, x ∉ endpoints i) ∧
  ∀ l r, consecutive Q l r →
    ∀ i j : Fin 12, i ≠ j →
      (∃ x ∈ endpoints i, onArc l r x) →
      (∃ y ∈ endpoints j, onArc l r y) → Incident i j

def endpointLabels : Fin 24 → Fin 12 :=
  ![1, 0, 4, 3, 2, 7, 6, 5, 2, 9, 8, 5, 3, 6, 4, 0, 11, 10, 8, 7, 10, 9, 1, 11]

def labelAt (j : ℕ) : Fin 12 :=
  endpointLabels ⟨j % 24, Nat.mod_lt _ (by decide)⟩

def greedyScan : List ℕ :=
  ((List.range 24).foldl (fun (state : List ℕ × List (Fin 12)) k =>
    let j := k + 6
    let next := labelAt j
    if ∃ i ∈ state.2, ¬ Incident i next then
      (state.1 ++ [(j - 1) % 24], [next])
    else
      (state.1, next :: state.2)) ([5], [])).1

/-- The concrete run uses a minimum partition, obtained starting at q. -/
theorem minimum_greedy_partition :
    (∀ j, Relation.ReflTransGen Cross 0 j) ∧ ¬ Incident 1 4 ∧
    admissible partition ∧ (∀ Q, admissible Q → partition.card ≤ Q.card) ∧
    greedyScan = [5, 13, 21, 1] := by
  sorry

def cycleEdges (cycle : List Vertex) (W : List ℕ) : Graph :=
  let through := cycle.tail ++ cycle.take 1
  (List.zip (List.zip cycle through) W).map fun ((u, v), w) => ⟨u, v, w⟩

def a2Cycle : List Vertex := [0, 1, 2, 9, 3, 4, 5, 10, 6, 7, 11, 8]

def a2Positions : Fin 12 → ℕ := ![0, 6, 14, 22, 30, 36, 48, 54, 62, 17, 39, 59]

def a2Outer : Graph := cycleEdges a2Cycle [14, 18, 1, 11, 22, 6, 6, 16, 6, 7, 11, 6]

def a2Inner : Graph := [⟨1, 12, 7⟩, ⟨9, 12, 12⟩, ⟨10, 12, 11⟩, ⟨11, 1, 9⟩]

def a2 : Graph := a2Outer ++ a2Inner

def referenceCycle : List Vertex := List.range 10

def alternative : Graph :=
  cycleEdges referenceCycle [14, 6, 12, 12, 22, 6, 22, 6, 18, 6] ++
    [⟨1, 8, 16⟩, ⟨2, 6, 18⟩]

def referenceTaxon : Fin 9 → Vertex := ![0, 1, 3, 4, 5, 6, 7, 8, 9]

def boundaryWeight (x y : ℕ) : ℕ :=
  ∑ i, ((endpoints i).filter (onArc x y)).card * splitWeights i

/-- A2's boundary and recursive base tree are the concrete graph used in the paper. -/
theorem source_construction :
    (∀ e ∈ a2Outer, ∃ (u v : Fin 12), u.val = e.left ∧ v.val = e.right ∧
      e.weight = boundaryWeight (a2Positions u) (a2Positions v)) ∧
    (∀ (u v : Fin 12), a2Positions u ∈ partition → a2Positions v ∈ partition →
      IsDistance a2Inner u.val v.val (extendedMetric (a2Positions u) (a2Positions v))) := by
  sorry

abbrev Point := ℚ × ℚ

def OnSegment (p a b : Point) : Prop :=
  ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ p.1 = (1 - t) * a.1 + t * b.1 ∧
    p.2 = (1 - t) * a.2 + t * b.2

def orientation (a b p : Point) : ℚ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

def AlongBoundary (cycle : List Vertex) (u v : Vertex) : Prop :=
  (u, v) ∈ List.zip cycle (cycle.tail ++ cycle.take 1)

def COOPDrawing (G : Graph) (pos : Vertex → Point) (cycle : List Vertex) : Prop :=
  cycle.Nodup ∧
  (∀ u v, AlongBoundary cycle u v → ∃ w, Link G u v w) ∧
  (∀ u v, AlongBoundary cycle u v → ∀ p ∈ vertices G, p ≠ u → p ≠ v →
    0 < orientation (pos u) (pos v) (pos p)) ∧
  (∀ u ∈ vertices G, ∀ v ∈ vertices G, pos u = pos v → u = v) ∧
  (∀ e ∈ G, ∀ v ∈ vertices G, OnSegment (pos v) (pos e.left) (pos e.right) →
    v = e.left ∨ v = e.right) ∧
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → ∀ p,
    OnSegment p (pos e.left) (pos e.right) → OnSegment p (pos f.left) (pos f.right) →
      ∃ v, (v = e.left ∨ v = e.right) ∧ (v = f.left ∨ v = f.right) ∧ p = pos v

def parabola (i : ℕ) : Point := (i, (i : ℚ)^2)

def a2Point (v : Vertex) : Point :=
  if v = 12 then ((11 : ℚ) / 3, (59 : ℚ) / 3)
  else parabola (a2Cycle.idxOf v)

/-- The drawings put the taxa on the outer boundary in the prescribed order. -/
theorem planar_face_counts :
    COOPDrawing a2 a2Point a2Cycle ∧ COOPDrawing alternative parabola referenceCycle ∧
    faceCount a2 = 4 ∧ faceCount alternative = 3 := by
  sorry

/-- Both graphs really compute the original split metric. -/
theorem realize_same_metric (i j : Fin 9) :
    IsDistance a2 i.val j.val (metric i j) ∧
    IsDistance alternative (referenceTaxon i) (referenceTaxon j) (metric i j) := by
  sorry

/-- No edge of the output may be pruned while preserving the original metric. -/
theorem no_edge_pruning (e : Edge) (he : e ∈ a2) :
    ∃ i j : Fin 9, ¬ IsDistance (a2.filter (· ≠ e)) i.val j.val (metric i j) := by
  sorry

def renamed (k v : ℕ) : ℕ := if v = 0 then 0 else 13 * k + v

def glued (G : Graph) (copies : ℕ) : Graph :=
  (List.range copies).flatMap fun k =>
    G.map fun e => ⟨renamed k e.left, renamed k e.right, e.weight⟩

def gluedMetric (k l : ℕ) (i j : Fin 9) : ℕ :=
  if k = l then metric i j else metric i 0 + metric 0 j

/-- Corollary 1, face excess persists under vertex sums. -/
theorem vertex_sum_faces (t : ℕ) (ht : 0 < t) :
    faceCount (glued a2 t) = 4 * t ∧ faceCount (glued alternative t) = 3 * t ∧
    ∀ (k l : Fin t) (i j : Fin 9),
      IsDistance (glued a2 t) (renamed k.val i.val) (renamed l.val j.val)
        (gluedMetric k.val l.val i j) ∧
      IsDistance (glued alternative t) (renamed k.val (referenceTaxon i))
        (renamed l.val (referenceTaxon j)) (gluedMetric k.val l.val i j) := by
  sorry

end

end CoopFaceExcess
