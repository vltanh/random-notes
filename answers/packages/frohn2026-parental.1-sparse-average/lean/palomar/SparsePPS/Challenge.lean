module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
This package describes the native depth-one relaxation over rational masses.
Random experiments transfer finite conditional moments to mean error bounds. -/

set_option autoImplicit false

@[expose] public section

namespace SparsePPS

open Classical
noncomputable section

structure Network where
  vertices : Finset ℕ
  arcs : Finset (ℕ × ℕ)
  root : ℕ
  state : ℕ → Bool

def parents (N : Network) (v : ℕ) : Finset ℕ := N.vertices.filter fun u =>
  (u, v) ∈ N.arcs

def children (N : Network) (u : ℕ) : Finset ℕ := N.vertices.filter fun v =>
  (u, v) ∈ N.arcs

def reaches (N : Network) (u v : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ N.arcs) u v

def leaves (N : Network) : Finset ℕ := N.vertices.filter fun v => children N v = ∅

def hybrids (N : Network) : Finset ℕ := N.vertices.filter fun v => (parents N v).card = 2

def upper (N : Network) : Finset ℕ := N.vertices.filter fun v =>
  ∀ h ∈ hybrids N, ¬ reaches N h v

def Valid (N : Network) : Prop :=
  N.root ∈ N.vertices ∧ (parents N N.root).card = 0 ∧ (children N N.root).card = 2 ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∀ v ∈ N.vertices, reaches N N.root v ∧
    ¬ Relation.TransGen (fun a b => (a, b) ∈ N.arcs) v v) ∧
  (∀ v ∈ N.vertices, v ≠ N.root →
    ((parents N v).card = 1 ∧ ((children N v).card = 0 ∨ (children N v).card = 2)) ∨
    ((parents N v).card = 2 ∧ (children N v).card = 1)) ∧
  (∀ v ∈ N.vertices, v ∉ leaves N →
    ∃ w ∈ children N v, (parents N w).card = 1) ∧
  (∀ h ∈ hybrids N, ∀ k ∈ hybrids N, h ≠ k → ¬ reaches N h k)

def positive (x : ℚ) : ℚ := max 0 x

def NativeFeasible (N : Network) (integer : Bool) (a : ℕ → Bool → ℚ) : Prop :=
  (∀ v ∈ N.vertices, ∀ s, 0 ≤ a v s ∧ a v s ≤ 1 ∧
    (integer = true → a v s = 0 ∨ a v s = 1)) ∧
  (∀ v ∈ leaves N, ∀ s, a v s = if s = N.state v then 1 else 0) ∧
  a N.root false + a N.root true ≤ 1 ∧
  (∀ v ∈ N.vertices, v ≠ N.root →
    a v false + a v true ≤ ∑ u ∈ parents N v, (a u false + a u true))

def NativeCost (N : Network) (a : ℕ → Bool → ℚ) : ℚ :=
  ∑ v ∈ N.vertices.erase N.root,
    (positive (a v false - ∑ u ∈ parents N v, a u false) +
     positive (a v true - ∑ u ∈ parents N v, a u true))

def ReducedFeasible (N : Network) (integer : Bool) (p : ℕ → ℚ) : Prop :=
  (∀ v ∈ upper N, 0 ≤ p v ∧ p v ≤ 1 ∧ (integer = true → p v = 0 ∨ p v = 1)) ∧
  (∀ v ∈ upper N, v ∈ leaves N → p v = if N.state v then 1 else 0)

def UpperCost (N : Network) (p : ℕ → ℚ) : ℚ :=
  ∑ e ∈ N.arcs.filter (fun e => e.1 ∈ upper N ∧ e.2 ∈ upper N), |p e.1 - p e.2|

def observedBelow (N : Network) (h : ℕ) (s : Bool) : Prop :=
  ∃ v ∈ leaves N, reaches N h v ∧ N.state v = s

def ReducedCost (N : Network) (p : ℕ → ℚ) : ℚ :=
  UpperCost N p + ∑ h ∈ hybrids N,
    (if observedBelow N h true then positive (1 - ∑ u ∈ parents N h, p u) else 0) +
    ∑ h ∈ hybrids N,
      (if observedBelow N h false then positive ((∑ u ∈ parents N h, p u)-1) else 0)

def NativeMinimum (N : Network) (integer : Bool) (c : ℚ) : Prop :=
  (∃ a, NativeFeasible N integer a ∧ NativeCost N a = c) ∧
  (∀ a, NativeFeasible N integer a → c ≤ NativeCost N a)

def FitchMinimum (N : Network) (c : ℚ) : Prop :=
  (∃ p, ReducedFeasible N true p ∧ UpperCost N p = c) ∧
  (∀ p, ReducedFeasible N true p → c ≤ UpperCost N p)

def sharp : Network where
  vertices := Finset.range 13
  arcs := {(0,1),(0,2),(1,3),(2,3),(1,4),(2,5),(3,6),
           (4,7),(4,8),(5,9),(5,10),(6,11),(6,12)}
  root := 0
  state := fun v => decide (v = 8 ∨ v = 10 ∨ v = 12)

structure FiniteLaw where
  support : Finset ℕ
  weight : ℕ → ℚ
  nonneg : ∀ k ∈ support, 0 ≤ weight k
  total : (∑ k ∈ support, weight k) = 1

def mean (law : FiniteLaw) (f : ℕ → ℚ) : ℚ :=
  ∑ k ∈ law.support, law.weight k * f k

def relative (delta score : ℚ) : ℚ := if score = 0 then 0 else delta / score

end
end SparsePPS

namespace SparsePPSChallenge

open SparsePPS

/-- Fractional and integer native programs have the same thresholds as the upper reduction. -/
theorem exact_elimination (N : Network) (hN : Valid N) (integer : Bool) (c : ℚ) :
    (∃ a, NativeFeasible N integer a ∧ NativeCost N a ≤ c) ↔
    (∃ p, ReducedFeasible N integer p ∧ ReducedCost N p ≤ c) := by
  sorry

theorem half_integral_optimum (N : Network) (hN : Valid N) :
    ∃ p, ReducedFeasible N false p ∧
      (∀ v ∈ upper N, p v = 0 ∨ p v = (1/2 : ℚ) ∨ p v = 1) ∧
      (∀ q, ReducedFeasible N false q → ReducedCost N p ≤ ReducedCost N q) := by
  sorry

theorem additive_bound (N : Network) (hN : Valid N) (f l i : ℚ)
    (hF : FitchMinimum N f) (hL : NativeMinimum N false l) (hI : NativeMinimum N true i) :
    f ≤ l ∧ l ≤ i ∧ i ≤ f + ((hybrids N).card : ℚ) := by
  sorry

theorem one_hybrid_sharp : NativeMinimum sharp false 2 ∧ NativeMinimum sharp true 3 := by
  sorry

/-- Conditional lost-leaf and reciprocal-score inequalities yield the two mean bounds. -/
theorem average_transfer (prior : FiniteLaw) (draw : ℕ → FiniteLaw)
    (height : ℕ → ℚ) (good : ℕ → ℕ → Bool) (i l a : ℕ → ℕ → ℚ)
    (n r : ℚ) (hn : 0 < n) (hr : 0 ≤ r) (hh : ∀ t ∈ prior.support, 0 ≤ height t)
    (hBad : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then 0 else 1) ≤ 80 * r * height t / n)
    (hRec : ∀ t ∈ prior.support,
      mean (draw t) (fun k => if good t k then (max 1 (i t k))⁻¹ else 0) ≤ 16 / n)
    (hScore : ∀ t ∈ prior.support, ∀ k ∈ (draw t).support,
      (i t k = 0 ∨ 1 ≤ i t k) ∧ 0 ≤ l t k ∧ l t k ≤ i t k ∧
      i t k ≤ a t k ∧ a t k ≤ 2 * i t k ∧ i t k - l t k ≤ r ∧
      a t k - i t k ≤ r * (8 * height t + 28)) :
    mean prior (fun t => mean (draw t) (fun k => relative (i t k - l t k) (i t k))) ≤
      (16 * r + 80 * r * mean prior height) / n ∧
    mean prior (fun t => mean (draw t) (fun k => relative (a t k - i t k) (i t k))) ≤
      (16 * r * (8 * mean prior height + 28) + 80 * r * mean prior height) / n := by
  sorry

end SparsePPSChallenge
