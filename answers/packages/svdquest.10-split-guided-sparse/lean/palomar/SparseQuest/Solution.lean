module

public import SparseQuest.Main

@[expose] public section

namespace SparseQuestChallenge

open SparseQuest
open MeasureTheory

/-- An incompatible pair has a quartet witness using any prescribed anchor. -/
theorem anchorWitness {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (A B : Split α) (inV : r ∈ V)
    (validA : ValidSplit V r A) (validB : ValidSplit V r B)
    (cross : Conflict A B) :
    ∃ q ⊆ V, q.card = 4 ∧ r ∈ q ∧ Witnesses q A B := by
  exact SparseQuest.anchorWitness V r A B inV validA validB cross

/-- Maximal compatible split systems from binary trees admit no extra split. -/
theorem binaryMaximal {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (T Y : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ Y) (compatible : CompatibleSet Y)
    (valid : ∀ A ∈ Y, ValidSplit V r A) : Y = T := by
  exact SparseQuest.binaryMaximal V r T Y inV enough binary contained compatible valid

/-- Theorem 1, exact recovery, query bound and unique sparse optimizer. -/
theorem exactAdaptive {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (binary : BinarySystem V r T) (contained : T ⊆ X)
    (valid : ∀ A ∈ X, ValidSplit V r A) :
    (∃ qs : List (Query α), Trace r T X qs T) ∧
    ∀ (qs : List (Query α)) (Y : Finset (Split α)),
      Trace r T X qs Y → CompatibleSet Y →
        Y = T ∧ qs.length ≤ X.card - (V.card - 3) ∧ (qs.map Prod.fst).Nodup ∧
        ∀ U : Finset (Split α), BinarySystem V r U → U ⊆ X → U ≠ T →
          score U qs < score T qs := by
  exact SparseQuest.exactAdaptive V r X T inV enough binary contained valid

/-- Theorem 3, a nonadaptive set of witnesses separates all competing binary
split systems, with the same deterministic error and erasure margin. -/
theorem transversalMargin {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (X T U : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (treeT : BinarySystem V r T) (treeU : BinarySystem V r U)
    (admitT : T ⊆ X) (admitU : U ⊆ X) (diff : U ≠ T)
    (S : Finset (Finset α)) (d e z : ℕ)
    (supports : ∀ q ∈ S, q.card = 4 ∧ q ⊆ V)
    (witnesses : ∀ A ∈ X, ∀ B ∈ X, Conflict A B →
      d ≤ (S.filter (fun q => Witnesses q A B)).card)
    (qs : List (Query α)) (distinct : (qs.map Prod.fst).Nodup)
    (observed : ∀ o ∈ qs, o.1 ∈ S)
    (wrong : (qs.filter (fun o => decide
      (¬ (T.filter (fun A => restrictSplit A o.1 = some o.2)).Nonempty))).length ≤ e)
    (omitted : S.card - qs.length ≤ z) (margin : 2 * e + z < d) :
    score U qs < score T qs := by
  exact SparseQuest.transversalMargin V r X T U inV enough treeT treeU admitT admitU diff S d e z supports witnesses qs distinct observed wrong omitted margin

/-- Theorem 4, fixed perfect path bound before any empirical deviation. -/
theorem firstError {α β Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (probe : List β → α)
    (trueAnswer : α → β) (estimate : Ω → α → β) (L : ℕ) (η : ENNReal)
    (pointwise : ∀ i < L, let q := probe (transcript probe trueAnswer i)
      μ {ω | estimate ω q ≠ trueAnswer q} ≤ η) :
    μ {ω | transcript probe (estimate ω) L ≠ transcript probe trueAnswer L} ≤
      (L : ENNReal) * η := by
  exact SparseQuest.firstError μ probe trueAnswer estimate L η pointwise

/-- The confidence-set rule keeps a population minimizer under uniform
score approximation on one support. -/
theorem confidenceContains {β : Type*} (f fh : β → ℝ)
    (truth bestObserved : β) (s : ℝ)
    (best : ∀ u, f truth ≤ f u) (bound : ∀ u, |fh u - f u| ≤ s) :
    fh truth ≤ fh bestObserved + 2 * s := by
  exact SparseQuest.confidenceContains f fh truth bestObserved s best bound

end SparseQuestChallenge
