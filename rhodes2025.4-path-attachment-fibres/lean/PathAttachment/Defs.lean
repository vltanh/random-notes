import Mathlib

/-! Finite strict-interior attachment laws on an ordered metric path.
The pair `left,right` is the barycentric transfer of an atom's positive weight
to the two knots bracketing its physical attachment point. -/
noncomputable section

namespace PathAttachment

structure Atom where
  edge : ℕ
  left : ℝ
  right : ℝ

def Atom.Positive (a : Atom) : Prop := 0 < a.left ∧ 0 < a.right
def Atom.weight (a : Atom) : ℝ := a.left + a.right
def Atom.point (t : ℕ → ℝ) (a : Atom) : ℝ :=
  (a.left * t a.edge + a.right * t (a.edge + 1)) / a.weight
def Atom.mass (a : Atom) (j : ℕ) : ℝ :=
  (if j = a.edge then a.left else 0) +
  (if j = a.edge + 1 then a.right else 0)
def Atom.prefix (a : Atom) (j : ℕ) : ℝ :=
  (if a.edge ≤ j then a.left else 0) +
  (if a.edge + 1 ≤ j then a.right else 0)
def Atom.potential (t : ℕ → ℝ) (a : Atom) (j : ℕ) : ℝ :=
  a.left * |t a.edge - t j| + a.right * |t (a.edge + 1) - t j|

def Valid {ι : Type*} (n : ℕ) (A : ι → Atom) : Prop :=
  ∀ i, (A i).Positive ∧ (A i).edge < n
def weight {ι : Type*} [Fintype ι] (A : ι → Atom) : ℝ := ∑ i, (A i).weight
def mass {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ := ∑ i, (A i).mass j
def prefix {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ := ∑ i, (A i).prefix j
def potential {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (A : ι → Atom) (j : ℕ) : ℝ :=
  ∑ i, (A i).potential t j
def profile {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (c : ℝ) (A : ι → Atom) (j : ℕ) : ℝ :=
  c + potential t A j
def slope {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (c : ℝ) (A : ι → Atom) (j : ℕ) : ℝ :=
  (profile t c A (j + 1) - profile t c A j) / (t (j + 1) - t j)
def Separated (W : Finset ℕ) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j → i + 1 < j ∨ j + 1 < i
def Incident (a : Atom) (j : ℕ) : Prop := j = a.edge ∨ j = a.edge + 1

end PathAttachment
