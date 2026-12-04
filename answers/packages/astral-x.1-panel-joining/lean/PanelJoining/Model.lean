import Mathlib

namespace PanelJoiningDraft

open Finset

/-- An orientation in each panel agrees on its common leaf set. -/
def Agree {Taxon : Type*} [DecidableEq Taxon]
    (a b P Q : Finset Taxon) : Prop :=
  a ∩ (P ∩ Q) = b ∩ (P ∩ Q)

/-- The two nonempty, disjoint children sum to their parent. -/
def Valid {Taxon : Type*} [DecidableEq Taxon]
    (family : Set (Finset Taxon)) (parent a b : Finset Taxon) : Prop :=
  parent ∈ family ∧ a ∈ family ∧ b ∈ family ∧
    a.Nonempty ∧ b.Nonempty ∧ Disjoint a b ∧ a ∪ b = parent

def Optimal {Tree : Type*} (space : Set Tree) (score : Tree → ℕ) (best : Tree) : Prop :=
  best ∈ space ∧ ∀ tree ∈ space, score tree ≤ score best

end PanelJoiningDraft
