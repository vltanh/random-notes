module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
Transport counts root-path occurrences by state and original arc.
The objectives use nonnegative rational arc costs. -/

set_option autoImplicit false

@[expose] public section

namespace MultisetPPS

structure Network where
  vertices : Finset ℕ
  arcs : Finset (ℕ × ℕ)
  root : ℕ

def arcRel (N : Network) (u v : ℕ) : Prop := (u, v) ∈ N.arcs

def RootedDAG (N : Network) : Prop :=
  N.root ∈ N.vertices ∧
  (∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices) ∧
  (∀ v ∈ N.vertices, Relation.ReflTransGen (arcRel N) N.root v) ∧
  (∀ v, ¬ Relation.TransGen (arcRel N) v v)

def leaves (N : Network) : Finset ℕ := N.vertices.filter fun v =>
  (N.arcs.filter fun e => e.1 = v) = ∅

/-- A root path omits its initial root from the list of vertices. -/
abbrev Path := List ℕ

def follows (N : Network) : ℕ → Path → Prop
  | _, [] => True
  | u, v :: rest => arcRel N u v ∧ follows N v rest

def lastVertex (N : Network) (p : Path) : ℕ := p.getLast?.getD N.root

structure Problem where
  network : Network
  states : Finset ℕ
  leafLabel : ℕ → ℕ
  required : ℕ → ℕ → ℕ
  cost : (ℕ × ℕ) → ℕ → ℕ → ℚ

def Valid (P : Problem) : Prop :=
  RootedDAG P.network ∧ P.states.Nonempty ∧
  (∀ v ∈ leaves P.network, P.leafLabel v ∈ P.states) ∧
  (∀ e ∈ P.network.arcs, ∀ a ∈ P.states, ∀ b ∈ P.states, 0 ≤ P.cost e a b)

structure Realization where
  paths : Finset Path
  state : Path → ℕ

def pathsAt (P : Problem) (T : Realization) (v : ℕ) : Finset Path :=
  T.paths.filter fun p => lastVertex P.network p = v

def count (P : Problem) (T : Realization) (v s : ℕ) : ℕ :=
  ((pathsAt P T v).filter fun p => T.state p = s).card

def Realizes (P : Problem) (T : Realization) : Prop :=
  [] ∈ T.paths ∧
  (∀ p ∈ T.paths,
    follows P.network P.network.root p ∧ T.state p ∈ P.states ∧
    (p ≠ [] → p.dropLast ∈ T.paths)) ∧
  (∀ v ∈ leaves P.network, (pathsAt P T v).card = 1 ∧
    count P T v (P.leafLabel v) = 1) ∧
  (∀ v ∈ P.network.vertices, v ∉ leaves P.network →
    ∀ s ∈ P.states, P.required v s ≤ count P T v s)

def RealizationCost (P : Problem) (T : Realization) : ℚ :=
  ∑ p ∈ T.paths.erase [], P.cost (lastVertex P.network p.dropLast, lastVertex P.network p)
    (T.state p.dropLast) (T.state p)

def Distinct (P : Problem) (T : Realization) : Prop :=
  ∀ v ∈ P.network.vertices, ∀ s ∈ P.states, count P T v s ≤ 1

def witnessBound (P : Problem) : ℕ :=
  (leaves P.network).card +
    ∑ v ∈ P.network.vertices \ leaves P.network, ∑ s ∈ P.states, P.required v s

structure Transport where
  multiplicity : ℕ → ℕ → ℕ
  matches : (ℕ × ℕ) → ℕ → ℕ → ℕ

def Legal (P : Problem) (F : Transport) : Prop :=
  (∑ s ∈ P.states, F.multiplicity P.network.root s) = 1 ∧
  (∀ v ∈ P.network.vertices, ∀ s ∈ P.states, F.multiplicity v s ≤ witnessBound P) ∧
  (∀ v ∈ leaves P.network, ∀ s ∈ P.states,
    F.multiplicity v s = if s = P.leafLabel v then 1 else 0) ∧
  (∀ v ∈ P.network.vertices, v ∉ leaves P.network →
    ∀ s ∈ P.states, P.required v s ≤ F.multiplicity v s) ∧
  (∀ e ∈ P.network.arcs, ∀ a ∈ P.states,
    (∑ b ∈ P.states, F.matches e a b) ≤ F.multiplicity e.1 a) ∧
  (∀ v ∈ P.network.vertices, v ≠ P.network.root → ∀ b ∈ P.states,
    F.multiplicity v b = ∑ e ∈ P.network.arcs.filter (fun e => e.2 = v),
      ∑ a ∈ P.states, F.matches e a b)

def TransportCost (P : Problem) (F : Transport) : ℚ :=
  ∑ e ∈ P.network.arcs, ∑ a ∈ P.states, ∑ b ∈ P.states,
    (F.matches e a b : ℚ) * P.cost e a b

def Minimum (P : Problem) (restricted : Bool) (c : ℚ) : Prop :=
  (∃ T, Realizes P T ∧ (restricted = true → Distinct P T) ∧ RealizationCost P T = c) ∧
  (∀ T, Realizes P T → (restricted = true → Distinct P T) → c ≤ RealizationCost P T)

def leadingDiamond : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (2, 5), (3, 6)}

def starProblem : Problem where
  network := ⟨Finset.range 21,
    leadingDiamond ∪ {(6, 7), (6, 8), (7, 9), (7, 12), (8, 15), (8, 18),
      (9, 10), (9, 11), (12, 13), (12, 14), (15, 16), (15, 17), (18, 19), (18, 20)},
    0⟩
  states := Finset.range 5
  leafLabel v := if v = 10 ∨ v = 13 then 1 else if v = 11 ∨ v = 14 then 2 else
    if v = 16 ∨ v = 19 then 3 else if v = 17 ∨ v = 20 then 4 else 0
  required := fun _ _ => 0
  cost := fun _ a b => if a = b then 0 else if a = 0 ∨ b = 0 then 1 else 2

def weightedProblem (heavy : ℚ) : Problem where
  network := ⟨Finset.range 9, leadingDiamond ∪ {(6, 7), (6, 8)}, 0⟩
  states := Finset.range 2
  leafLabel v := if v = 8 then 1 else 0
  required := fun _ _ => 0
  cost := fun e a b => if a = b then 0 else if e = (3, 6) then 1 else heavy

end MultisetPPS

namespace MultisetPPSChallenge

open MultisetPPS

/-- Bounded integer transport and parental realizations have the same feasible cost thresholds. -/
theorem exact_transport (P : Problem) (hP : Valid P) (c : ℚ) :
    (∃ T, Realizes P T ∧ RealizationCost P T ≤ c) ↔
      (∃ F, Legal P F ∧ TransportCost P F ≤ c) := by
  sorry

/-- Hamming scores permit distinct copies with state-membership requirements. -/
theorem hamming_distinct (P : Problem) (hP : Valid P)
    (hRequired : ∀ v ∈ P.network.vertices, ∀ s ∈ P.states, P.required v s ≤ 1)
    (hHamming : ∀ e ∈ P.network.arcs, ∀ a ∈ P.states, ∀ b ∈ P.states,
      P.cost e a b = if a = b then 0 else 1)
    (T : Realization) (hT : Realizes P T) :
    ∃ U, Realizes P U ∧ Distinct P U ∧ RealizationCost P U ≤ RealizationCost P T := by
  sorry

theorem uniform_star_example :
    Minimum starProblem false 4 ∧ Minimum starProblem true 5 := by
  sorry

theorem weighted_diamond_example (heavy : ℚ) (h : 1 < heavy) :
    Minimum (weightedProblem heavy) false 1 ∧ Minimum (weightedProblem heavy) true heavy := by
  sorry

end MultisetPPSChallenge
