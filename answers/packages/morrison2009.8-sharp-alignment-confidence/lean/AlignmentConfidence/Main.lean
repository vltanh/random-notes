import Mathlib

open scoped BigOperators
noncomputable section

namespace AlignmentConfidence

structure AlignmentDAG (v e : ℕ) where
  source : Fin v
  sink : Fin v
  tail : Fin e → Fin v
  head : Fin e → Fin v
  source_lt_sink : source < sink
  order : ∀ a, tail a < head a

def follows {v e : ℕ} (G : AlignmentDAG v e) : Fin v → List (Fin e) → Fin v → Prop
  | i, [], j => i = j
  | i, a :: rest, j => i = G.tail a ∧ follows G (G.head a) rest j

structure PathLaw {v e : ℕ} (G : AlignmentDAG v e) where
  support : Finset (List (Fin e))
  mass : List (Fin e) → ℝ
  nonneg : ∀ p ∈ support, 0 ≤ mass p
  total : ∑ p ∈ support, mass p = 1
  valid : ∀ p ∈ support, follows G G.source p G.sink

def arcMarginal {v e : ℕ} {G : AlignmentDAG v e} (P : PathLaw G) (a : Fin e) : ℝ :=
  ∑ p ∈ P.support, if a ∈ p then P.mass p else 0

def outMass {v e : ℕ} (G : AlignmentDAG v e) (f : Fin e → ℝ) (i : Fin v) : ℝ :=
  ∑ a : Fin e, if G.tail a = i then f a else 0

def inMass {v e : ℕ} (G : AlignmentDAG v e) (f : Fin e → ℝ) (i : Fin v) : ℝ :=
  ∑ a : Fin e, if G.head a = i then f a else 0

def UnitFlow {v e : ℕ} (G : AlignmentDAG v e) (f : Fin e → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧
    ∀ i, outMass G f i - inMass G f i =
      (if i = G.source then 1 else if i = G.sink then -1 else 0)

def hasSegment {e : ℕ} (whole segment : List (Fin e)) : Prop :=
  ∃ left right, whole = left ++ segment ++ right

noncomputable def segmentMass {v e : ℕ} {G : AlignmentDAG v e}
    (P : PathLaw G) (s : List (Fin e)) : ℝ := by
  classical
  exact ∑ p ∈ P.support, if hasSegment p s then P.mass p else 0

def ColumnGroupWeight {n m : ℕ} (column : Fin n → Fin m) (w : Fin n → ℝ)
    (c : Fin m) : ℝ :=
  ∑ i : Fin n, if column i = c then w i else 0

noncomputable def columnMean {n m : ℕ} (column : Fin n → Fin m) (w agree : Fin n → ℝ)
    (c : Fin m) : ℝ :=
  (∑ i : Fin n, if column i = c then w i * agree i else 0) /
    ColumnGroupWeight column w c

end AlignmentConfidence
