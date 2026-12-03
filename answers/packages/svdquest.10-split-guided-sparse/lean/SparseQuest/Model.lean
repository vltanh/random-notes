module

public import Mathlib

@[expose] public section

namespace SparseQuest

abbrev Split (α : Type*) := Finset α
abbrev Resolution (α : Type*) := Finset (Finset α)
abbrev Query (α : Type*) := Finset α × Resolution α

section Splits

variable {α : Type*} [DecidableEq α]

def ValidSplit (V : Finset α) (anchor : α) (A : Split α) : Prop :=
  A ⊆ V ∧ anchor ∉ A ∧ 2 ≤ A.card ∧ 2 ≤ (V \ A).card

def Conflict (A B : Split α) : Prop :=
  (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∩ B).Nonempty

def CompatibleSet (T : Finset (Split α)) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, ¬ Conflict A B

def BinarySystem (V : Finset α) (anchor : α) (T : Finset (Split α)) : Prop :=
  (∀ A ∈ T, ValidSplit V anchor A) ∧ CompatibleSet T ∧ T.card = V.card - 3

def restrictSplit (A q : Finset α) : Option (Resolution α) :=
  if (A ∩ q).card = 2 ∧ (q \ A).card = 2 then
    some {A ∩ q, q \ A}
  else
    none

def Displays (T : Finset (Split α)) (o : Query α) : Prop :=
  ∃ A ∈ T, restrictSplit A o.1 = some o.2

def Witnesses (q A B : Finset α) : Prop :=
  match restrictSplit A q, restrictSplit B q with
  | some u, some v => u ≠ v
  | _, _ => False

instance (q A B : Finset α) : Decidable (Witnesses q A B) := by
  unfold Witnesses
  split <;> infer_instance

def update (X : Finset (Split α)) (o : Query α) : Finset (Split α) :=
  X.filter (fun A => restrictSplit A o.1 = none ∨ restrictSplit A o.1 = some o.2)

noncomputable def updateSets (X : Finset (Split α)) (q : Finset α)
    (possible : Finset (Resolution α)) : Finset (Split α) := by
  classical
  exact X.filter (fun A => ∀ u, restrictSplit A q = some u → u ∈ possible)

inductive Trace (anchor : α) (T : Finset (Split α)) :
    Finset (Split α) → List (Query α) → Finset (Split α) → Prop
  | done (X : Finset (Split α)) : Trace anchor T X [] X
  | next {X Y : Finset (Split α)} {qs : List (Query α)} {o : Query α}
      (a : anchor ∈ o.1)
      (w : ∃ A ∈ X, ∃ B ∈ X, Conflict A B ∧ Witnesses o.1 A B)
      (good : Displays T o) (rest : Trace anchor T (update X o) qs Y) :
        Trace anchor T X (o :: qs) Y

noncomputable def score (T : Finset (Split α)) (qs : List (Query α)) : ℕ := by
  classical
  exact (qs.filter (fun o => decide (Displays T o))).length

end Splits

def transcript {α β : Type*} (probe : List β → α) (answer : α → β) : ℕ → List β
  | 0 => []
  | k + 1 =>
    let h := transcript probe answer k
    h ++ [answer (probe h)]

end SparseQuest
