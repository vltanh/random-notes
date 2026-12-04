module

public import Mathlib

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace TaxonSplits

abbrev Distance (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

abbrev Split (n : ℕ) :=
  {s : Finset (Fin n) // 2 ≤ s.card ∧ s.card+2 ≤ n ∧ ∀ i ∈ s, (i : Fin n).val ≠ 0}

def opposite {n : ℕ} (s : Split n) : Finset (Fin n) := Finset.univ \ s.val

def Compatible {n : ℕ} (s t : Split n) : Prop :=
  (s.val ∩ t.val).card = 0 ∨ (s.val ∩ opposite t).card = 0 ∨
    (opposite s ∩ t.val).card = 0 ∨ (opposite s ∩ opposite t).card = 0

structure Display (n : ℕ) where
  splits : Finset (Split n)
  deficit : Split n → ℝ

def ValidDisplay {n : ℕ} (tree : Display n) : Prop :=
  (∀ s ∈ tree.splits, 0 < tree.deficit s ∧ tree.deficit s < 1) ∧
    ∀ s ∈ tree.splits, ∀ t ∈ tree.splits, Compatible s t

def splitType {n : ℕ} (s : Split n) (i j : Fin n) : Prop := i ∈ s.val ↔ j ∈ s.val

noncomputable def coefficient {n : ℕ} (s : Split n) (i j : Fin n) : ℝ :=
  if i = j then 0
  else if i ∈ s.val ∧ j ∈ s.val then 2 * ((opposite s).card.choose 2 : ℝ) / 3
  else if i ∉ s.val ∧ j ∉ s.val then 2 * (s.val.card.choose 2 : ℝ) / 3
  else -((s.val.card-1 : ℕ) : ℝ) * (((opposite s).card-1 : ℕ) : ℝ) / 3

noncomputable def quartetTree {n : ℕ} (tree : Display n) (i j k l : Fin n) : ℝ := by
  classical
  let U : Finset (Fin n) := {i,j,k,l}
  let active := tree.splits.filter fun s => (U ∩ s.val).card = 2
  let z := ∏ s ∈ active, 1 - tree.deficit s
  exact if ∃ s ∈ active, splitType s i j then 1 - 2*z/3 else z/3

noncomputable def TreeF {n : ℕ} (tree : Display n) : Distance n :=
  fun i j => if i = j then 0 else
    ∑ k : Fin n, ∑ l : Fin n,
      if k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l then quartetTree tree i j k l else 0

noncomputable def τ {n : ℕ} (tree : Display n) : ℝ :=
  ∑ s ∈ tree.splits, tree.deficit s

noncomputable def base {n : ℕ} (i j : Fin n) : ℝ :=
  if i = j then 0 else ((n-2).choose 2 : ℝ)/3

noncomputable def FirstOrder {n : ℕ} (tree : Display n) (i j : Fin n) : ℝ :=
  base i j + ∑ s ∈ tree.splits, tree.deficit s * coefficient s i j

noncomputable def MixtureF {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ) :
    Distance n := fun i j => ∑ k, w k * TreeF (tree k) i j

noncomputable def MixtureLinear {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ) :
    Distance n := fun i j => ∑ k, w k * FirstOrder (tree k) i j

noncomputable def Error {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ) : ℝ :=
  ((n-2).choose 2 : ℝ)/3 * (∑ k, w k * (τ (tree k))^2)

noncomputable def D {n : ℕ} (F : Distance n) : Distance n :=
  fun i j => if i = j then 0 else 2 * ((n-2).choose 2 : ℝ) - F i j

noncomputable def κ (n : ℕ) : ℝ := ((n-1 : ℕ) : ℝ) * ((n-2 : ℕ) : ℝ) / 6

noncomputable def weight {n z : ℕ} (tree : Fin z → Display n) (w : Fin z → ℝ) (s : Split n) : ℝ :=
  κ n * (∑ k, if s ∈ (tree k).splits then w k * (tree k).deficit s else 0)

noncomputable def leafOffset {n : ℕ} (s : Split n) (i : Fin n) : ℝ :=
  if i ∈ s.val then -((opposite s).card.choose 2 : ℝ)/3 else -(s.val.card.choose 2 : ℝ)/3

noncomputable def fourPoint {n : ℕ} (d : Distance n) (a a' b b' : Fin n) : ℝ :=
  max 0 (max (d a b+d a' b') (d a b'+d a' b) - d a a' - d b b') / 2

def IsIndex {n : ℕ} (d : Distance n) (s : Split n) (z : ℝ) : Prop :=
  (∀ a ∈ s.val, ∀ a' ∈ s.val, ∀ b ∈ opposite s, ∀ b' ∈ opposite s, z ≤ fourPoint d a a' b b') ∧
  ∃ a ∈ s.val, ∃ a' ∈ s.val, ∃ b ∈ opposite s, ∃ b' ∈ opposite s, fourPoint d a a' b b' = z

noncomputable def splitEigenvalue {n : ℕ} (s : Split n) : ℝ :=
  (n : ℝ) * ((s.val.card-1 : ℕ) : ℝ) * (((opposite s).card-1 : ℕ) : ℝ)/3

noncomputable def splitVector {n : ℕ} (s : Split n) (i : Fin n) : ℝ :=
  if i ∈ s.val then Real.sqrt (((opposite s).card : ℝ) / ((s.val.card : ℝ) * n))
  else -Real.sqrt ((s.val.card : ℝ) / (((opposite s).card : ℝ) * n))

noncomputable def dot {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i*b i

noncomputable def mul {n : ℕ} (F : Distance n) (a : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, F i j*a j

def Centered {n : ℕ} (v : Fin n → ℝ) : Prop := (∑ i, v i) = 0

def Leading {n : ℕ} (F : Distance n) (v : Fin n → ℝ) : Prop :=
  Centered v ∧ dot v v = 1 ∧
    ∀ u : Fin n → ℝ, Centered u → dot u u = 1 → dot u (mul F u) ≤ dot v (mul F v)

def OperatorError {n : ℕ} (F G : Distance n) (r : ℝ) : Prop :=
  ∀ u : Fin n → ℝ, Centered u → dot (mul (F-G) u) (mul (F-G) u) ≤ r^2 * dot u u

end TaxonSplits
