module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace CycleConfidence

abbrev Quartet (d : ℕ) := {q : Fin 4 → Fin d // StrictMono q}
abbrev Split := Fin 3
abbrev Comparison (d : ℕ) := Quartet d × Split × Split
abbrev QuartetLaw (d : ℕ) := Quartet d → Split → ℝ
abbrev Gene (d : ℕ) := Quartet d → Split

structure Cycle (d : ℕ) where
  order : Equiv.Perm (Fin d)
  hybrid : Fin d
  anchored : (order.symm hybrid).val = 0

def Contains {d : ℕ} (q : Quartet d) (x : Fin d) : Prop := ∃ i, q.val i = x

def rank {d : ℕ} (c : Cycle d) (q : Quartet d) (k : Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin 4 => c.order.symm (q.val j) < c.order.symm (q.val k)).card

def crossing {d : ℕ} (c : Cycle d) (q : Quartet d) : Split :=
  if (rank c q 1 + 2) % 4 = rank c q 0 then 0
  else if (rank c q 2 + 2) % 4 = rank c q 0 then 1 else 2

def pathMajor {d : ℕ} (c : Cycle d) (q : Quartet d) : Split :=
  if rank c q 1 / 2 = rank c q 0 / 2 then 0
  else if rank c q 2 / 2 = rank c q 0 / 2 then 1 else 2

def ThreeOnly (a b c : Split) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def CycleSigns {d : ℕ} (law : QuartetLaw d) (c : Cycle d) : Prop :=
  ∀ q, (Contains q c.hybrid → ∀ a ≠ crossing c q, law q (crossing c q) < law q a) ∧
    (¬Contains q c.hybrid →
      ∀ a b, ThreeOnly (pathMajor c q) a b →
        law q a = law q b ∧ law q a < law q (pathMajor c q))

def TreeSigns {d : ℕ} (law : QuartetLaw d) : Prop :=
  ∀ q, ∃ a b c, ThreeOnly a b c ∧ law q b = law q c ∧ law q b ≤ law q a

def CorrectSigns {d : ℕ} (law : QuartetLaw d) (ev : Set (Comparison d)) : Prop :=
  ∀ r ∈ ev, law r.1 r.2.2 < law r.1 r.2.1

def Retained {d : ℕ} (candidate : Cycle d) (ev : Set (Comparison d)) : Prop :=
  ∀ q, (Contains q candidate.hybrid →
      ∀ a ≠ crossing candidate q, (q, crossing candidate q, a) ∉ ev) ∧
    (¬Contains q candidate.hybrid →
      ∀ a b, ThreeOnly (pathMajor candidate q) a b →
        (q, a, pathMajor candidate q) ∉ ev ∧ (q, b, pathMajor candidate q) ∉ ev ∧
        (q, a, b) ∉ ev ∧ (q, b, a) ∉ ev)

def TreeRetained {d : ℕ} (ev : Set (Comparison d)) : Prop :=
  ¬ ∃ q a b c, ThreeOnly a b c ∧ (q, a, c) ∈ ev ∧ (q, b, c) ∈ ev

def SameOrder {d : ℕ} (c c' : Cycle d) : Prop :=
  ∃ (shift : ℕ) (reverse : Bool), ∀ i : Fin d,
    (c'.order.symm (c.order i)).val =
      (if reverse then shift + d - i.val else shift + i.val) % d

def Identifies {d : ℕ} (c c' : Cycle d) : Prop :=
  SameOrder c c' ∧ (5 ≤ d → c.hybrid = c'.hybrid)

def RequiredTests {d : ℕ} (c : Cycle d) (panel : Finset (Quartet d)) :
    Set (Comparison d) :=
  {r | r.1 ∈ panel ∧ r.2.1 ≠ crossing c r.1 ∧ r.2.2 = crossing c r.1}

def Consecutive {d : ℕ} (c : Cycle d) (q : Quartet d) : Prop :=
  ∃ k : ℕ, 0 < k ∧ Contains q c.hybrid ∧
    ∀ j : Fin 4, q.val j ≠ c.hybrid →
      k ≤ (c.order.symm (q.val j)).val ∧ (c.order.symm (q.val j)).val < k+3

def SparsePanel {d : ℕ} (c : Cycle d) (panel : Finset (Quartet d)) : Prop :=
  (panel.card ≤ d-3+(if 5 ≤ d then 2 else 0)) ∧ (∀ q ∈ panel, Contains q c.hybrid) ∧
  (∀ q, Consecutive c q → q ∈ panel) ∧
  (5 ≤ d → ∀ x, (∀ q ∈ panel, Contains q x) → x = c.hybrid)

noncomputable def evidence (a b : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (a+1), ((a+b+1).choose j : ℝ)) /
    (((a+b+1 : ℕ) : ℝ) * ((a+b).choose a : ℝ))

def observedCount {d : ℕ} {Ω : Type*} (X : ℕ → Ω → Gene d) (x : Ω)
    (q : Quartet d) (a : Split) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t => X t x q = a).card

noncomputable def prefixEvidence {d : ℕ} {Ω : Type*} (X : ℕ → Ω → Gene d)
    (x : Ω) (r : Comparison d) (n : ℕ) : ℝ :=
  evidence (observedCount X x r.1 r.2.1 n) (observedCount X x r.1 r.2.2 n)

def EverBy {d : ℕ} {Ω : Type*} (X : ℕ → Ω → Gene d) (x : Ω)
    (β : ℝ) (n : ℕ) : Set (Comparison d) :=
  {r | r.2.1 ≠ r.2.2 ∧ ∃ t ≤ n, 1/β ≤ prefixEvidence X x r t}

end CycleConfidence

namespace CycleConfidenceChallenge

open CycleConfidence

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

end CycleConfidenceChallenge
