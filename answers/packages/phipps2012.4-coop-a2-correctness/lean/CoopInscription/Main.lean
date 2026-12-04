import Mathlib

/-!
# A four-split obstruction to metric realization by Algorithm A2

The-Anh Vu-Le directed this draft with OpenAI Codex assistance.
Unfinished proof bodies are marked by 'sorry'. Compilation is deferred.
-/

namespace CoopInscription

open scoped BigOperators NNReal

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Open clockwise arc in a fixed linear numbering of circle positions.
    Equal ends mean a full turn excluding that point. -/
def onArc (left right point : ℕ) : Prop :=
  if left < right then left < point ∧ point < right else left < point ∨ point < right

def consecutive (vertices : Finset ℕ) (left right : ℕ) : Prop :=
  left ∈ vertices ∧ right ∈ vertices ∧
    ∀ other ∈ vertices, ¬ onArc left right other

structure SplitSystem (m : ℕ) where
  period : ℕ
  taxa : Finset ℕ
  ends : Fin m → ℕ × ℕ
  weight : Fin m → ℝ≥0

variable {m : ℕ}

def SplitSystem.endpoint (S : SplitSystem m) (i : Fin m) (second : Bool) : ℕ :=
  if second then (S.ends i).2 else (S.ends i).1

def SplitSystem.sameGap (S : SplitSystem m) (u v : ℕ) : Prop :=
  ∃ l r, consecutive S.taxa l r ∧ onArc l r u ∧ onArc l r v

def SplitSystem.joint (S : SplitSystem m) (i j : Fin m) : Prop :=
  ∃ a b, S.sameGap (S.endpoint i a) (S.endpoint j b)

def SplitSystem.cross (S : SplitSystem m) (i j : Fin m) : Prop :=
  onArc (S.ends i).1 (S.ends i).2 (S.ends j).1 ≠
    onArc (S.ends i).1 (S.ends i).2 (S.ends j).2

def SplitSystem.incident (S : SplitSystem m) (i j : Fin m) : Prop :=
  S.cross i j ∨ S.joint i j

def SplitSystem.valid (S : SplitSystem m) : Prop :=
  2 ≤ S.taxa.card ∧
  (∀ x ∈ S.taxa, x < S.period) ∧
  (∀ i b, S.endpoint i b < S.period ∧ S.endpoint i b ∉ S.taxa) ∧
  (∀ i j a b, S.endpoint i a = S.endpoint j b → i = j ∧ a = b) ∧
  (∀ i, ¬ S.sameGap (S.ends i).1 (S.ends i).2) ∧
  (∀ i j, S.joint i j → ¬ S.cross i j) ∧
  (∀ i, 0 < S.weight i)

def SplitSystem.sep (S : SplitSystem m) (i : Fin m) (x y : ℕ) : Prop :=
  onArc (S.ends i).1 (S.ends i).2 x ≠ onArc (S.ends i).1 (S.ends i).2 y

def SplitSystem.d (S : SplitSystem m) (x y : ℕ) : ℝ≥0 :=
  ∑ i, if S.sep i x y then S.weight i else 0

def SplitSystem.clockwise (S : SplitSystem m) (x y : ℕ) : ℝ≥0 :=
  if x = y then 0 else
    ∑ i, (if onArc x y (S.ends i).1 then S.weight i else 0) +
      (if onArc x y (S.ends i).2 then S.weight i else 0)

def SplitSystem.boundaryDistance (S : SplitSystem m) (x y : ℕ) : ℝ≥0 :=
  min (S.clockwise x y) (S.clockwise y x)

def SplitSystem.partitionPoints (S : SplitSystem m) (Z : Finset ℕ) : Prop :=
  Z.Nonempty ∧ ∀ v ∈ Z, v < S.period ∧ ∀ i d, v ≠ S.endpoint i d

def SplitSystem.cliqueArcs (S : SplitSystem m) (Z : Finset ℕ) : Prop :=
  ∀ l r, consecutive Z l r → ∀ i j : Fin m, i ≠ j →
    ∀ a b, onArc l r (S.endpoint i a) → onArc l r (S.endpoint j b) → S.incident i j

def SplitSystem.gapsIntact (S : SplitSystem m) (Z : Finset ℕ) : Prop :=
  ∀ l r, consecutive Z l r → ∀ i j a b,
    S.sameGap (S.endpoint i a) (S.endpoint j b) →
      onArc l r (S.endpoint i a) → onArc l r (S.endpoint j b)

abbrev WeightedEdges := ℕ → ℕ → ℝ≥0 → Prop

def WeightedEdges.symmetric (E : WeightedEdges) : Prop :=
  ∀ u v w, E u v w → E v u w

def WeightedEdges.union (E F : WeightedEdges) : WeightedEdges :=
  fun u v w => E u v w ∨ F u v w

inductive WalkWeight (E : WeightedEdges) : ℕ → ℕ → ℝ≥0 → Prop
  | nil (x : ℕ) : WalkWeight E x x 0
  | cons {x y z : ℕ} {w w' : ℝ≥0} :
      E x y w → WalkWeight E y z w' → WalkWeight E x z (w + w')

def IsDistance (E : WeightedEdges) (x y : ℕ) (w : ℝ≥0) : Prop :=
  IsLeast {c | WalkWeight E x y c} w

def SplitSystem.boundary (S : SplitSystem m) (Z : Finset ℕ) : WeightedEdges :=
  fun x y w => x ≠ y ∧
    ((consecutive (S.taxa ∪ Z) x y ∧ w = S.clockwise x y) ∨
      (consecutive (S.taxa ∪ Z) y x ∧ w = S.clockwise y x))

def SplitSystem.onlyContacts (S : SplitSystem m) (Z : Finset ℕ) (H : WeightedEdges) :
    Prop :=
  ∀ x y w, H x y w → (x ∈ S.taxa → x ∈ Z) ∧ (y ∈ S.taxa → y ∈ Z)

def SplitSystem.realizesOn (S : SplitSystem m) (Z : Finset ℕ) (H : WeightedEdges) :
    Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, IsDistance H x y (S.d x y)

def SplitSystem.inscriptionDistance (S : SplitSystem m) (Z : Finset ℕ) (x y : ℕ) : ℝ≥0 :=
  min (S.boundaryDistance x y)
    (sInf {c | ∃ p ∈ Z, ∃ q ∈ Z,
      c = S.boundaryDistance x p + S.d p q + S.boundaryDistance q y})

/-- Proposition 1, replacing interior excursions by the restricted metric. -/
theorem inscription_formula (S : SplitSystem m) (Z : Finset ℕ) (H : WeightedEdges)
    (hs : S.valid) (hz : S.partitionPoints Z) (hSym : H.symmetric)
    (hc : S.onlyContacts Z H) (hr : S.realizesOn Z H)
    (x y : ℕ) (hx : x ∈ S.taxa) (hy : y ∈ S.taxa) :
    IsDistance ((S.boundary Z).union H) x y (S.inscriptionDistance Z x y) ∧
      S.d x y ≤ S.inscriptionDistance Z x y := by
  sorry

/-- Theorem 2, a sufficient condition for exact inscription. -/
theorem unsplit_gaps_sound (S : SplitSystem m) (Z : Finset ℕ) (H : WeightedEdges)
    (hs : S.valid) (hz : S.partitionPoints Z) (hSym : H.symmetric)
    (hc : S.onlyContacts Z H) (hr : S.realizesOn Z H)
    (hClique : S.cliqueArcs Z) (hGap : S.gapsIntact Z) :
    S.realizesOn S.taxa ((S.boundary Z).union H) := by
  sorry

def witness (weights : Fin 4 → ℝ≥0) : SplitSystem 4 where
  period := 16
  taxa := {0, 4, 6, 8, 12, 14}
  ends := ![(3, 7), (1, 9), (5, 13), (11, 15)]
  weight := weights

def witnessPartition : Finset ℕ := {2, 10}

def witnessInterior (weights : Fin 4 → ℝ≥0) : WeightedEdges :=
  fun x y w => ((x = 2 ∧ y = 10) ∨ (x = 10 ∧ y = 2)) ∧
    w = weights 1 + weights 2

/-- The valid two-point partition in Theorem 1 is globally minimum. -/
theorem witness_admissible (weights : Fin 4 → ℝ≥0) (hPos : ∀ i, 0 < weights i) :
    let S := witness weights
    S.valid ∧ S.partitionPoints witnessPartition ∧ S.cliqueArcs witnessPartition ∧
      (∀ Z, S.partitionPoints Z → S.cliqueArcs Z → witnessPartition.card ≤ Z.card) ∧
      (∀ x ∈ S.taxa, ∀ y ∈ S.taxa, x ≠ y → 0 < S.d x y) ∧
      (∀ i j, i ≠ j → S.cross i j ∨
        (∃ k, S.cross i k ∧ S.cross k j)) ∧
      ¬ S.incident 0 3 := by
  sorry

/-- Theorem 1, target and pre-pruning length of the concrete construction. -/
theorem witness_distance (weights : Fin 4 → ℝ≥0) (hPos : ∀ i, 0 < weights i) :
    let S := witness weights
    let H := witnessInterior weights
    S.realizesOn witnessPartition H ∧ S.d 0 8 = weights 1 + weights 2 ∧
      IsDistance ((S.boundary witnessPartition).union H) 0 8
        (S.d 0 8 + 2 * min (weights 0) (min (weights 1) (weights 3))) := by
  sorry

/-- Section 3, endpoint replacement verifies safe pruning. -/
theorem replaceable_edges_preserve (E F : WeightedEdges)
    (hSub : ∀ x y w, F x y w → E x y w)
    (hReplace : ∀ x y w, E x y w → ∃ c ≤ w, WalkWeight F x y c)
    (x y : ℕ) (w : ℝ≥0) :
    IsDistance E x y w → IsDistance F x y w := by
  sorry

end

end CoopInscription
