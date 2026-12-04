module

public import Mathlib

set_option autoImplicit false

@[expose] public section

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

namespace TaxonSplitsChallenge

open TaxonSplits

theorem tree_expansion {n : ℕ} (hn : 4 ≤ n) (tree : Display n) (hv : ValidDisplay tree) :
    ∀ i j, |TreeF tree i j - FirstOrder tree i j| ≤
      ((n-2).choose 2 : ℝ)/3 * (τ tree)^2 := by
  sorry

theorem mixture_expansion {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k)) :
    ∀ i j, |MixtureF tree w i j - MixtureLinear tree w i j| ≤ Error tree w := by
  sorry

theorem edge_distance_identity {n : ℕ} (s : Split n) (i j : Fin n) (h : i ≠ j) :
    -coefficient s i j = leafOffset s i + leafOffset s j +
      κ n * (if splitType s i j then 0 else 1) := by
  sorry

theorem isolation_lipschitz {n : ℕ} (P Q : Distance n) (s : Split n)
    (p q E : ℝ) (hE : 0 ≤ E) (hP : IsIndex P s p) (hQ : IsIndex Q s q)
    (herror : ∀ i j, |P i j - Q i j| ≤ E) :
    |p - q| ≤ 2*E := by
  sorry

/-- The circular split isolation identity is supplied by Bandelt--Dress. -/
theorem threshold_support {n z : ℕ} (hn : 4 ≤ n) (tree : Fin z → Display n)
    (w : Fin z → ℝ) (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, ValidDisplay (tree k))
    (obs : Distance n) (r c : ℝ) (hr : 0 ≤ r)
    (hobs : ∀ i j, |obs i j - MixtureF tree w i j| ≤ r)
    (hindex : ∀ s, IsIndex (D (MixtureLinear tree w)) s (weight tree w s))
    (hc : 2*(Error tree w+r) ≤ c)
    (hwmin : ∀ s, 0 < weight tree w s → c < weight tree w s - 2*(Error tree w+r)) :
    ∀ s t, IsIndex (D obs) s t → (c < t ↔ 0 < weight tree w s) := by
  sorry

theorem split_eigenpair {n : ℕ} (s : Split n) :
    Centered (splitVector s) ∧ dot (splitVector s) (splitVector s) = 1 ∧
    (∀ i, mul (coefficient s) (splitVector s) i = splitEigenvalue s * splitVector s i) ∧
    ∀ v, Centered v → dot v (splitVector s) = 0 → dot v (mul (coefficient s) v) ≤ 0 := by
  sorry

theorem spectral_sign {n : ℕ} (s : Split n) (F : Distance n)
    (hF : ∀ i j, F i j = F j i) (θ R : ℝ) (hθ : 0 < θ) (hR : 0 ≤ R)
    (v : Fin n → ℝ) (hv : Leading F v)
    (herror : OperatorError F ((fun i j => base i j) + θ • coefficient s) R)
    (hgap : R < θ * splitEigenvalue s)
    (hmarg : ∀ i, Real.sqrt 2 * R / (θ*splitEigenvalue s - R) < |splitVector s i|) :
    (∀ i, 0 < v i ↔ i ∈ s.val) ∨ (∀ i, 0 < v i ↔ i ∈ opposite s) := by
  sorry

end TaxonSplitsChallenge
