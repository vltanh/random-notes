import Mathlib

namespace TripleImage

/-- Membership of xy|z is supplied with symmetric first two arguments. -/
abbrev TripleTable (X : Type) := X → X → X → Prop

def seedCandidate {X : Type} (R : TripleTable X) (Y : Set X) (a b c : X) :
    Set X :=
  {x | x = c ∨ (x ∈ Y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬ R b c x)}

def candidateFirstTwo {X : Type} (R : TripleTable X) (Y W : Set X)
    (a b : X) : Prop :=
  (∀ x ∈ W, x ∈ Y ∧ x ≠ a ∧ x ≠ b) ∧
  (∀ c ∈ W, ∀ x ∈ Y, x ∉ W → x ≠ b → R b c x ∧ ¬ R a c b) ∧
  (∀ c ∈ W, ∀ x ∈ W, c ≠ x → ¬ R b c x)

def tableEntryContains {X : Type} (row : X × X × X) (b : X) : Prop :=
  row.1 = b ∨ row.2.1 = b ∨ row.2.2 = b

def earlierThanActive {X : Type} (order : X → ℕ) (discarded active : Set X) : Prop :=
  ∀ x ∈ discarded, ∀ y ∈ active, order x < order y

end TripleImage
