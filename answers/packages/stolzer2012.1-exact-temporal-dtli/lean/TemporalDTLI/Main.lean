import Mathlib

/-!
# Exact temporal optimization in the Stolzer DTLI model

The-Anh Vu-Le directed this work with OpenAI Codex assistance.
The draft separates local scored DTLI productions from their timing edges.
-/

namespace TemporalDTLI

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

structure Transfer (Species : Type) where
  donorParent : Species
  recipientParent : Species
  donor : Species
  recipient : Species

variable {Species State : Type}

abbrev Rank (S : Type) := S → ℕ

def lower (ρ : Rank Species) (t : Transfer Species) : ℕ :=
  max (ρ t.donorParent) (ρ t.recipientParent)

def upper (ρ : Rank Species) (t : Transfer Species) : ℕ :=
  min (ρ t.donor) (ρ t.recipient)

def beforeEndpoints (ρ : Rank Species) (a b : Transfer Species) : Prop :=
  ρ a.donorParent < ρ b.donor ∧ ρ a.donorParent < ρ b.recipient ∧
    ρ a.recipientParent < ρ b.donor ∧ ρ a.recipientParent < ρ b.recipient

/-- Lemma 1, four timing arcs are equivalent to one window inequality. -/
theorem window_edges (ρ : Rank Species) (a b : Transfer Species) :
    beforeEndpoints ρ a b ↔ lower ρ a < upper ρ b := by
  sorry

def Respects (ρ : Rank Species) (rel : Species → Species → Prop) : Prop :=
  ∀ a b, rel a b → ρ a < ρ b

def Acyclic (rel : Species → Species → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen rel x x

/-- The all-species timing graph is acyclic exactly when a ranking exists. -/
theorem acyclic_rank [Fintype Species] (rel : Species → Species → Prop) :
    Acyclic rel ↔ ∃ ρ : Rank Species, Respects ρ rel := by
  sorry

/-- Relative ordering of the active species can be extended to the full order. -/
theorem active_rank_extends [Fintype Species] (anc : Species → Species → Prop)
    (ha : Acyclic anc) (active : Finset Species) (ρA : Rank Species)
    (hDistinct : ∀ s ∈ active, ∀ t ∈ active, ρA s = ρA t → s = t)
    (hOrder : ∀ s ∈ active, ∀ t ∈ active,
      Relation.TransGen anc s t → ρA s < ρA t) :
    ∃ ρ : Rank Species, Respects ρ anc ∧
      ∀ s ∈ active, ∀ t ∈ active, (ρ s < ρ t ↔ ρA s < ρA t) := by
  sorry

inductive History (Species : Type) where
  | leaf
  | fork (localCost : ℕ) (transfer : Option (Transfer Species))
      (left right : History Species)

def allTransfers : History Species → List (Transfer Species)
  | .leaf => []
  | .fork _ event left right =>
      event.toList ++ allTransfers left ++ allTransfers right

def ancestorTransfers : History Species → List (Transfer Species × Transfer Species)
  | .leaf => []
  | .fork _ event left right =>
      (event.toList.flatMap fun t => (allTransfers left ++ allTransfers right).map (t, ·)) ++
      ancestorTransfers left ++ ancestorTransfers right

def historyCost : History Species → ℕ
  | .leaf => 0
  | .fork c _ left right => c + historyCost left + historyCost right

/-- The use of option gives a sentinel earlier than every species rank. -/
def early (bound : Option ℕ) (x : ℕ) : Prop :=
  ∀ b, bound = some b → b < x

def pushBound (bound : Option ℕ) (x : ℕ) : Option ℕ :=
  some (max (bound.getD 0) x)

def Admissible (ρ : Rank Species) (bound : Option ℕ) : History Species → Prop
  | .leaf => True
  | .fork _ none left right =>
      Admissible ρ bound left ∧ Admissible ρ bound right
  | .fork _ (some t) left right =>
      lower ρ t < upper ρ t ∧ early bound (upper ρ t) ∧
      Admissible ρ (pushBound bound (lower ρ t)) left ∧
      Admissible ρ (pushBound bound (lower ρ t)) right

/-- The inherited maximum summarizes every ancestor-transfer comparison. -/
theorem incoming_bound_equiv (ρ : Rank Species) (bound : Option ℕ) (h : History Species) :
    Admissible ρ bound h ↔
      (∀ t ∈ allTransfers h, lower ρ t < upper ρ t ∧ early bound (upper ρ t)) ∧
      (∀ pair ∈ ancestorTransfers h, lower ρ pair.1 < upper ρ pair.2) := by
  sorry

structure Rule (State Species : Type) where
  leftState : State
  rightState : State
  cost : ℕ
  transfer : Option (Transfer Species)

inductive Chart (State Species : Type) where
  | leaf (accepted : State → Prop)
  | fork (rules : State → List (Rule State Species)) (left right : Chart State Species)

inductive Derives : Chart State Species → State → History Species → Prop
  | leaf {z : State} {accept : State → Prop} :
      accept z → Derives (.leaf accept) z .leaf
  | fork {rules : State → List (Rule State Species)} {left right : Chart State Species}
      {z : State} {α : Rule State Species} {hl hr : History Species} :
      α ∈ rules z → Derives left α.leftState hl → Derives right α.rightState hr →
      Derives (.fork rules left right) z (.fork α.cost α.transfer hl hr)

def minimum (scores : List (Option ℕ)) : Option ℕ :=
  scores.foldl (fun prev next =>
    match prev, next with
    | some p, some q => some (min p q)
    | some p, none => some p
    | none, curr => curr) none

def nextBound (ρ : Rank Species) (b : Option ℕ) :
    Option (Transfer Species) → Option (Option ℕ)
  | none => some b
  | some t =>
      if lower ρ t < upper ρ t ∧ early b (upper ρ t) then some (pushBound b (lower ρ t))
      else none

def best (ρ : Rank Species) :
    Chart State Species → State → Option ℕ → Option ℕ
  | .leaf accept, z, _ => if accept z then some 0 else none
  | .fork rules left right, z, b =>
      minimum ((rules z).map fun α => do
        let b' ← nextBound ρ b α.transfer
        let l ← best ρ left α.leftState b'
        let r ← best ρ right α.rightState b'
        pure (α.cost + l + r))

/-- Theorem 1, local minimization for a fixed species ranking. -/
theorem fixed_rank_optimum (ρ : Rank Species) (b : Option ℕ)
    (C : Chart State Species) (z : State) (c : ℕ) :
    best ρ C z b = some c ↔
      IsLeast {score | ∃ H, Derives C z H ∧ Admissible ρ b H ∧ historyCost H = score} c := by
  sorry

def rankingComplete (anc : Species → Species → Prop) (orders : List (Rank Species)) : Prop :=
  (∀ ρ ∈ orders, Respects ρ anc) ∧
    ∀ H : History Species, (∃ ρ, Respects ρ anc ∧ Admissible ρ none H) →
      ∃ ρ ∈ orders, Admissible ρ none H

/-- Theorem 1, minimization over all admissible root states and sufficient rankings. -/
theorem undated_optimum (anc : Species → Species → Prop)
    (orders : List (Rank Species)) (ho : rankingComplete anc orders)
    (C : Chart State Species) (rootStates : List State) (c : ℕ) :
    minimum (orders.flatMap fun ρ => rootStates.map fun z => best ρ C z none) = some c ↔
      IsLeast {score | ∃ z ∈ rootStates, ∃ H, Derives C z H ∧
        (∃ ρ, Respects ρ anc ∧ Admissible ρ none H) ∧ historyCost H = score} c := by
  sorry

end

end TemporalDTLI
