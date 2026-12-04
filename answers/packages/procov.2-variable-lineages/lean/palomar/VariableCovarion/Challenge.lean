import Mathlib

/-! Draft finite-state statements for procov.2. -/

open Finset Matrix MeasureTheory
open scoped BigOperators Interval

namespace VariableCovarion

abbrev RM (A : Type) := Matrix A A ℝ

variable {H A G : Type} [Fintype H] [Fintype A] [Fintype G]
  [DecidableEq H] [DecidableEq A] [DecidableEq G]

def stochastic {U : Type} [Fintype U] (m : RM U) : Prop :=
  (∀ i j, 0 ≤ m i j) ∧ ∀ i, ∑ j, m i j = 1

def generator {U : Type} [Fintype U] (m : RM U) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ m i j) ∧ ∀ i, ∑ j, m i j = 0

def probabilityRow {U : Type} [Fintype U] (v : U → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1

noncomputable def matExp {U : Type} [Fintype U] [DecidableEq U] (m : RM U) : RM U :=
  ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (m ^ n)

def switchLift (s : RM H) : RM (H × A) :=
  fun i j => if i.2 = j.2 then s i.1 j.1 else 0

def basisLift (v : RM A) : RM (H × A) :=
  fun i j => if i.1 = j.1 then v i.2 j.2 else 0

def jointGenerator (s : RM H) (d : H → ℝ) (r : RM A) : RM (H × A) :=
  fun i j => switchLift s i j + (if i.1 = j.1 then d i.1 * r i.2 j.2 else 0)

def modalMatrix (blocks : A → RM H) : RM (H × A) :=
  fun i j => if i.2 = j.2 then blocks i.2 i.1 j.1 else 0

structure Segment (H : Type) where
  duration : ℝ
  switching : RM H
  multipliers : H → ℝ

def modalGenerator (s : RM H) (d : H → ℝ) (lambda : ℝ) : RM H :=
  s + diagonal (fun h => lambda * d h)

inductive Piece (H G : Type) where
  | interval (s : Segment H)
  | pulse (k : RM H)
  | shared (flag : G) (no yes : RM H)

noncomputable def densePiece (r : RM A) (flags : G → Bool) : Piece H G → RM (H × A)
  | .interval s => matExp (s.duration • jointGenerator s.switching s.multipliers r)
  | .pulse k => switchLift k
  | .shared g no yes => switchLift (if flags g then yes else no)

noncomputable def modePiece (lambda : ℝ) (flags : G → Bool) : Piece H G → RM H
  | .interval s => matExp (s.duration • modalGenerator s.switching s.multipliers lambda)
  | .pulse k => k
  | .shared g no yes => if flags g then yes else no

noncomputable def denseEdge (r : RM A) (flags : G → Bool) (path : List (Piece H G)) :
    RM (H × A) :=
  (path.map (densePiece r flags)).prod

noncomputable def modeEdge (lambda : A → ℝ) (flags : G → Bool) (path : List (Piece H G)) :
    A → RM H :=
  fun j => (path.map (modePiece (lambda j) flags)).prod

def eligibility (active : Finset H) (h : H → ℝ) : ℝ := ∑ i ∈ active, h i

def membershipPulse (active : Finset H) (inactive : H) (renewal : H → ℝ)
    (on off : ℝ) : RM H :=
  fun i j => if i ∈ active then
    (if i = j then 1-off else 0) + (if j = inactive then off else 0)
  else (if i = j then 1-on else 0) + on * renewal j

def redraw (intensity : ℝ) (rho : H → ℝ) : RM H :=
  fun i j => intensity * (rho j - if i = j then 1 else 0)

noncomputable def endpointLaw (tau : ℝ) (s : RM H) (h : H → ℝ) : H → ℝ :=
  vecMul h (matExp (tau • s))

noncomputable def occupationCount (nu tau : ℝ) (s : RM H) (d h : H → ℝ) : ℝ :=
  nu * (∫ u in (0 : ℝ)..tau, ∑ i, endpointLaw u s h i * d i)

noncomputable def integratedBlock (tau : ℝ) (s : RM H) (d : H → ℝ) : H → ℝ :=
  let generator : RM (Option H) := fun i j => match i, j with
    | some u, some v => s u v
    | some u, none => d u
    | none, _ => 0
  fun i => matExp (tau • generator) (some i) none

def depended (seen : Finset G) (f : (G → Bool) → ℝ) : Prop :=
  ∀ a b, (∀ g ∈ seen, a g = b g) → f a = f b

noncomputable def flagAverage (rate : G → ℝ) (f : (G → Bool) → ℝ) : ℝ :=
  ∑ z : G → Bool, (∏ g, if z g then rate g else 1-rate g) * f z

def substitute (seen : Finset G) (values prior : G → Bool) : G → Bool :=
  fun g => if g ∈ seen then values g else prior g

noncomputable def reduceFlags (rate : G → ℝ) (seen : Finset G)
    (f : (G → Bool) → ℝ) (prior : G → Bool) : ℝ :=
  flagAverage rate (fun values => f (substitute seen values prior))

theorem hidden_marginal (tau : ℝ) (h : H → ℝ) (x : A → ℝ)
    (s : RM H) (d : H → ℝ) (r : RM A) (hx : probabilityRow x)
    (hr : generator r) (j : H) :
    (∑ y : A, vecMul (fun i : H × A => h i.1 * x i.2)
      (matExp (tau • jointGenerator s d r)) (j,y)) = endpointLaw tau s h j := by
  sorry

theorem membership_change (active : Finset H) (inactive : H) (renewal h : H → ℝ)
    (f g : ℝ) (hinactive : inactive ∉ active) (hrenew : probabilityRow renewal)
    (hsupported : ∀ i, i ∉ active → renewal i = 0) (hh : probabilityRow h) :
    eligibility active (vecMul h (membershipPulse active inactive renewal f g)) =
      (1-g) * eligibility active h + f * (1-eligibility active h) := by
  sorry

theorem calibrated_arrival (tau speed : ℝ) (h0 h1 : H → ℝ)
    (ht : 0 < tau) (hg : 0 < speed) (hh0 : probabilityRow h0) (hh1 : probabilityRow h1)
    (hreach : ∀ i, Real.exp (-tau*speed) * h0 i ≤ h1 i) :
    let persistence := Real.exp (-tau*speed)
    let target := fun i => (h1 i - persistence*h0 i)/(1-persistence)
    probabilityRow target ∧ generator (redraw speed target) ∧
      endpointLaw tau (redraw speed target) h0 = h1 := by
  sorry

theorem count_block (nu tau : ℝ) (h d : H → ℝ) (s : RM H) :
    occupationCount nu tau s d = nu * ∑ i, h i * integratedBlock tau s d i := by
  sorry

theorem spectral_edge (r v inverse : RM A) (lambda : A → ℝ) (flags : G → Bool)
    (hvi : v * inverse = 1) (hiv : inverse * v = 1)
    (hdiag : inverse * r * v = diagonal lambda) (path : List (Piece H G)) :
    denseEdge r flags path =
      basisLift v * modalMatrix (modeEdge lambda flags path) * basisLift inverse := by
  sorry

theorem likelihood_pullback (r v inverse : RM A) (lambda : A → ℝ) (flags : G → Bool)
    (hvi : v * inverse = 1) (hiv : inverse * v = 1)
    (hdiag : inverse * r * v = diagonal lambda) (path : List (Piece H G))
    (partials : H × A → ℝ) :
    mulVec (denseEdge r flags path) partials =
      mulVec (basisLift v) (mulVec (modalMatrix (modeEdge lambda flags path))
        (mulVec (basisLift inverse) partials)) := by
  sorry

theorem integrate_disjoint_flags (rate : G → ℝ) (local other : Finset G)
    (disjoint : Disjoint local other) (f g : (G → Bool) → ℝ)
    (hf : depended local f) (hg : depended other g) :
    flagAverage rate (fun z => f z * g z) =
      flagAverage rate (fun z => reduceFlags rate local f z * g z) := by
  sorry

end VariableCovarion
