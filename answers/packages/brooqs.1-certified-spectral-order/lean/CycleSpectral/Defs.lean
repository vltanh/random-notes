module

public import Mathlib

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace CycleSpectral

structure Parameters (d : ℕ) where
  inheritance : ℝ
  survival : Fin (d - 2) → ℝ

def Positive {d : ℕ} (p : Parameters d) : Prop :=
  0 < p.inheritance ∧ p.inheritance < 1 ∧ ∀ i, 0 < p.survival i ∧ p.survival i < 1

def rotateIndex {d : ℕ} (i : Fin d) (shift : ℕ) : Fin d :=
  ⟨(i.val + shift) % d, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

def samePair {d : ℕ} (i j a b : Fin d) : Prop :=
  (i = a ∧ j = b) ∨ (j = a ∧ i = b)

noncomputable def parentTerm {d : ℕ} (p : Parameters d) (shift : ℕ)
    (i j a b c e : Fin d) : ℝ := by
  classical
  exact if a < b ∧ b < c ∧ c < e then
    let w := rotateIndex a shift
    let x := rotateIndex b shift
    let y := rotateIndex c shift
    let z := rotateIndex e shift
    let q := ∏ k : Fin (d - 2),
      if b.val + shift ≤ k.val + 1 ∧ k.val + 1 < c.val + shift then p.survival k else 1
    if samePair i j w x ∨ samePair i j y z then 1 - 2*q/3
    else if samePair i j w y ∨ samePair i j w z ∨
      samePair i j x y ∨ samePair i j x z then q/3 else 0
    else 0

noncomputable def parentMatrix {d : ℕ} (p : Parameters d) (shift : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
    parentTerm p shift i j a b c e

noncomputable def populationF {d : ℕ} (p : Parameters d) :
    Matrix (Fin d) (Fin d) ℝ :=
  p.inheritance • parentMatrix p 0 + (1-p.inheritance) • parentMatrix p 1

def SymmetricConstant {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, F i j = F j i) ∧ ∃ ρ : ℝ, ∀ i, (∑ j, F i j) = ρ

noncomputable def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i, u i * v i

def Centered {d : ℕ} (v : Fin d → ℝ) : Prop := (∑ i, v i) = 0

noncomputable def applyMatrix {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : Fin d → ℝ := fun i => ∑ j, F i j * v j

structure TwoPlane {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) where
  u : Fin d → ℝ
  v : Fin d → ℝ
  high : ℝ
  low : ℝ
  eigen_u : applyMatrix F u = (fun i => high * u i)
  eigen_v : applyMatrix F v = (fun i => low * v i)
  unit_u : dot u u = 1
  unit_v : dot v v = 1
  ortho : dot u v = 0
  centered_u : Centered u
  centered_v : Centered v
  ordered : low ≤ high

def Separated {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (plane : TwoPlane F)
    (δ : ℝ) : Prop :=
  ∀ w : Fin d → ℝ, Centered w → dot w plane.u = 0 → dot w plane.v = 0 →
    dot w (applyMatrix F w) ≤ (plane.low - δ) * dot w w

def points {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (plane : TwoPlane F)
    (i : Fin d) : ℝ × ℝ := (plane.u i, plane.v i)

noncomputable def polar (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 then Real.arctan (p.2 / p.1)
  else if p.1 < 0 then
    Real.arctan (p.2 / p.1) + (if 0 ≤ p.2 then Real.pi else -Real.pi)
  else if 0 ≤ p.2 then Real.pi/2 else -Real.pi/2

def cycleIndex {d : ℕ} (start i : Fin d) (reverse : Bool) : Fin d :=
  if reverse then
    ⟨(start.val + d - i.val) % d,
      Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  else rotateIndex start i.val

def AngularOrder {d : ℕ} (rows : Fin d → ℝ × ℝ) (order : Equiv.Perm (Fin d)) : Prop :=
  (∀ i, rows i ≠ (0,0)) ∧ ∃ (start : Fin d) (reverse : Bool),
    StrictMono fun i : Fin d => polar (rows (order (cycleIndex start i reverse)))

noncomputable def wedge (p q : ℝ × ℝ) : ℝ := p.1*q.2 - p.2*q.1

def HasMargin {d : ℕ} (rows : Fin d → ℝ × ℝ) (order : Equiv.Perm (Fin d)) (η : ℝ) :
    Prop :=
  AngularOrder rows order ∧
    ∀ i, η ≤ |wedge (rows (order i)) (rows (order (rotateIndex i 1)))|

def CenteredError {d : ℕ} (F G : Matrix (Fin d) (Fin d) ℝ) (e : ℝ) : Prop :=
  ∀ w : Fin d → ℝ, Centered w →
    dot (applyMatrix (F-G) w) (applyMatrix (F-G) w) ≤ e^2 * dot w w

def Recovers {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (order : Equiv.Perm (Fin d)) : Prop :=
  ∃ (plane : TwoPlane F) (δ : ℝ), 0 < δ ∧ Separated plane δ ∧ AngularOrder (points plane) order

noncomputable def reflectedFive (a b : ℝ) : Parameters 5 :=
  ⟨1/2, fun i => if i.val = 1 then 1-b else 1-a⟩

noncomputable def boundaryPattern (d : ℕ) : Parameters d :=
  ⟨4999/5000, fun i =>
    if i.val = d-8 ∨ i.val = d-6 ∨ i.val = d-3 then 1/100000 else 999999/1000000⟩

noncomputable def binaryReplay : Parameters 5 :=
  ⟨999999/1000000, fun i =>
    if i.val = 0 then 1/10 else if i.val = 1 then 99999999/100000000
    else 9999999999999/10000000000000⟩

def movedTwenty : Equiv.Perm (Fin 20) :=
  (Equiv.swap 17 19).trans (Equiv.swap 17 18)

noncomputable def HoeffdingBound (d m : ℕ) (δ η : ℝ) : ℝ :=
  2 * (d.choose 2 : ℝ) * Real.exp
    (-2 * (m : ℝ) * (δ * η / (((d-1 : ℕ) : ℝ) * (8+2*η) * ((d-2).choose 2 : ℝ)))^2)

end CycleSpectral
