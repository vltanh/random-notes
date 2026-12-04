module

public import CycleConfidence.Defs

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace CycleConfidence

/-- The closed rational expression for the uniform mixture. -/
theorem integral_evidence (a b : ℕ) :
    (∫ t in (0:ℝ)..1, (1+t)^a * (1-t)^b) = evidence a b := by
  sorry

/-- The stated strict quartet signs retain the correct cycle under any valid certificates. -/
theorem retained_cycle {d : ℕ} (law : QuartetLaw d) (c : Cycle d)
    (ev : Set (Comparison d)) (hmodel : CycleSigns law c) (hev : CorrectSigns law ev) :
    Retained c ev := by
  sorry

/-- Ordinary trees remain possible under valid certificates. -/
theorem retained_tree {d : ℕ} (law : QuartetLaw d) (ev : Set (Comparison d))
    (hmodel : TreeSigns law) (hev : CorrectSigns law ev) :
    TreeRetained ev := by
  sorry

/-- A linear-sized panel fixes the full local orientation once its signs are known. -/
theorem sparse_panel_exists {d : ℕ} (hd : 4 ≤ d) (c : Cycle d) :
    ∃ panel, SparsePanel c panel := by
  sorry

theorem sparse_identifies {d : ℕ} (hd : 4 ≤ d) (trueCycle proposed : Cycle d)
    (law : QuartetLaw d) (panel : Finset (Quartet d))
    (hmodel : CycleSigns law trueCycle) (hpanel : SparsePanel proposed panel)
    (hproof : CorrectSigns law (RequiredTests proposed panel)) :
    Identifies trueCycle proposed := by
  sorry

theorem false_sign_anytime {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (hx : ∀ t, Measurable (X t)) (hi : iIndepFun X μ)
    (law : QuartetLaw d) (hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (r : Comparison d) (hneq : r.2.1 ≠ r.2.2) (hnull : law r.1 r.2.1 ≤ law r.1 r.2.2)
    (β : ℝ) (hβ : 0 < β ∧ β < 1) :
    (μ {x | ∃ n, r ∈ EverBy X x β n}).toReal ≤ β := by
  sorry

theorem joint_coverage {d : ℕ} (hd : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (hx : ∀ t, Measurable (X t)) (hi : iIndepFun X μ)
    (law : QuartetLaw d) (hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    (μ {x | ∃ n, ¬ CorrectSigns law (EverBy X x (α / (6 * (d.choose 4 : ℝ))) n)}).toReal ≤ α := by
  sorry

theorem sparse_confirmation {d : ℕ} (hd : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (hx : ∀ t, Measurable (X t)) (hi : iIndepFun X μ)
    (law : QuartetLaw d) (hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (proposed : Cycle d) (panel : Finset (Quartet d)) (hpanel : SparsePanel proposed panel)
    (hfalse : TreeSigns law ∨ ∃ trueCycle, CycleSigns law trueCycle ∧ ¬Identifies trueCycle proposed)
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    (μ {x | ∃ n, RequiredTests proposed panel ⊆ EverBy X x α n}).toReal ≤ α := by
  sorry

theorem detect_gap {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Gene d)
    (hx : ∀ t, Measurable (X t)) (hi : iIndepFun X μ)
    (law : QuartetLaw d) (hlaw : ∀ t q a, (μ {x | X t x q = a}).toReal = law q a)
    (r : Comparison d) (hneq : r.2.1 ≠ r.2.2) (β Δ : ℝ) (hβ : 0 < β ∧ β < 1)
    (hΔ : 0 < Δ ∧ Δ ≤ 1) (hgap : Δ ≤ law r.1 r.2.1 - law r.1 r.2.2)
    (n : ℕ) (hn : 16/Δ^2 * Real.log (4/(β*Δ)) ≤ n) :
    (μ {x | r ∉ EverBy X x β n}).toReal ≤ Real.exp (-(n : ℝ)*Δ^2/32) := by
  sorry

end CycleConfidence
