import BoundaryTrees

open BoundaryTrees

namespace BoundaryTreesChallenge

theorem three_port_boundary (f A B : Spectrum)
    (hf : positiveNormalized f) (hbound : unitBounded f)
    (hA : ∀ h : Character, 0 < A h) (hB : ∀ h : Character, 0 < B h)
    (hweight : A 0 + B 0 = 1) :
    (∃ L R Z : Spectrum, starMatch f A B L R Z) ↔ localCriterion f A B := by
  sorry

theorem three_port_connectors (f A B : Spectrum)
    (hf : positiveNormalized f) (hbound : unitBounded f)
    (hA : ∀ h : Character, 0 < A h) (hB : ∀ h : Character, 0 < B h)
    (hweight : A 0 + B 0 = 1) (hcase : localCriterion f A B) :
    starMatch f A B (leftConnector f A B) (rightConnector f A B) (hybridConnector f A B) ∧
      ∀ L R Z : Spectrum, starMatch f A B L R Z →
        L = leftConnector f A B ∧ R = rightConnector f A B ∧ Z = hybridConnector f A B := by
  sorry

theorem two_nonidentity_backbone_obstruction (a b A B : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hA : 0 < A) (hB : 0 < B) :
    let q := quartetTotal a b A B
    let p := quartetProducts a b A B
    q - p.1 = A*b*(1-a^2) ∧ q - p.2.1 = B*a*(1-b^2) ∧
      q - p.2.2 = A*b*(1-a^2) + B*a*(1-b^2) ∧
      p.1 < q ∧ p.2.1 < q ∧ p.2.2 < q := by
  sorry

theorem supported_tree_comparison {X : Type} [Fintype X] [DecidableEq X]
    {anchor : X} (hn : 3 ≤ Fintype.card X) (u : WeightedTree X anchor)
    (t : TreeSplits X anchor) (model : Model) (ctmc : Bool) :
    (∃ v : WeightedTree X anchor, v.toTreeSplits = t ∧
      (∀ s ∈ v.sides, allowed model ctmc (v.spectrum s)) ∧
      ∀ labels : X → Character, treeFourier u labels = treeFourier v labels) ↔
    (∀ s ∈ u.sides, allowed model ctmc (u.spectrum s)) ∧
      (∀ s ∈ u.sides, u.spectrum s ≠ identity → s ∈ t.sides) := by
  sorry

end BoundaryTreesChallenge
