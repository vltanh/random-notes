import Mathlib

namespace StarStickinessDraft

open scoped BigOperators
open MeasureTheory

abbrev LeafPair (X : Type*) := {p : Finset X // p.card = 2}

noncomputable def pairOf {X : Type*} [DecidableEq X] (x y : X) (h : x ≠ y) :
    LeafPair X :=
  ⟨{x, y}, by simp [h]⟩

noncomputable def Radius {E : Type*} (y : E → ℝ) : ℝ :=
  sSup (Set.range y) - sInf (Set.range y)

noncomputable def MinimumSet {E : Type*} [Fintype E] (y : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∀ f, y e ≤ y f

noncomputable def MaximumSet {E : Type*} [Fintype E] (y : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∀ f, y f ≤ y e

noncomputable def RayDifference {E : Type*} [Fintype E] [DecidableEq E]
    (y : E → ℝ) (w : Finset E) : ℝ := by
  classical
  exact (if (MaximumSet y ∩ w).Nonempty then 1 else 0) -
    (if MinimumSet y ⊆ w then 1 else 0)

def Ultra {X : Type*} [DecidableEq X] (y : LeafPair X → ℝ) : Prop :=
  ∀ (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    y (pairOf a c hac) ≤ max (y (pairOf a b hab)) (y (pairOf b c hbc))

def PairConnected {X : Type*} [DecidableEq X] (w : Finset (LeafPair X)) (a b : X) : Prop :=
  ∃ e ∈ w, a ∈ e.val ∧ b ∈ e.val

noncomputable def ConnectedCompletion {X : Type*} [Fintype X] [DecidableEq X]
    (w : Finset (LeafPair X)) : Finset (LeafPair X) := by
  classical
  exact Finset.univ.filter fun e =>
    ∀ a ∈ e.val, ∀ b ∈ e.val, Relation.ReflTransGen (PairConnected w) a b

def PartitionSet {X : Type*} [Fintype X] [DecidableEq X]
    (w : Finset (LeafPair X)) : Prop :=
  ConnectedCompletion w = w

noncomputable def SampleSlope {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (weight : I → ℝ) (data : I → E → ℝ) (w : Finset E) : ℝ :=
  ∑ i, weight i * Radius (data i) * RayDifference (data i) w

noncomputable def SampleLoss {I E : Type*} [Fintype I]
    (weight : I → ℝ) (data : I → E → ℝ) (u : E → ℝ) : ℝ :=
  ∑ i, weight i * Radius (fun e => u e - data i e) ^ 2

def PositiveAllocation {I E : Type*} [Fintype I] [Fintype E]
    (weight : I → ℝ) (data : I → E → ℝ) : Prop :=
  ∃ a b : I → E → ℝ,
    (∀ i e, 0 ≤ a i e ∧ 0 ≤ b i e) ∧
    (∀ i e, e ∉ MinimumSet (data i) → a i e = 0) ∧
    (∀ i e, e ∉ MaximumSet (data i) → b i e = 0) ∧
    (∀ i, (∑ e, a i e) = weight i * Radius (data i)) ∧
    (∀ i, (∑ e, b i e) = weight i * Radius (data i)) ∧
    ∀ e, (∑ i, a i e) = ∑ i, b i e

def ImplicationsClosed {I X : Type*} [Fintype X] [DecidableEq X]
    (weight : I → ℝ) (data : I → LeafPair X → ℝ)
    (w : Finset (LeafPair X)) : Prop :=
  ∀ i, 0 < weight i → 0 < Radius (data i) →
    (MaximumSet (data i) ∩ w).Nonempty → MinimumSet (data i) ⊆ w

noncomputable def relabelPair {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (e : LeafPair X) : LeafPair X :=
  ⟨e.val.map p.toEmbedding, by simpa using e.property⟩

noncomputable def relabel {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (y : LeafPair X → ℝ) : LeafPair X → ℝ :=
  fun e => y (relabelPair p e)

noncomputable def PopulationLoss {E : Type*}
    (law : Measure (E → ℝ)) (u : E → ℝ) : ℝ :=
  ∫ y, Radius (fun e => u e - y e) ^ 2 ∂law

end StarStickinessDraft
