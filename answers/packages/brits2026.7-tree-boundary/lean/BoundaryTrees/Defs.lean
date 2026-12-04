import Mathlib

namespace BoundaryTrees

abbrev Character := ZMod 2 × ZMod 2
abbrev Spectrum := Character → ℝ

def identity : Spectrum := fun _ => 1

def positiveNormalized (a : Spectrum) : Prop :=
  a 0 = 1 ∧ ∀ h : Character, 0 < a h

def unitBounded (a : Spectrum) : Prop :=
  ∀ h : Character, a h ≤ 1

inductive Model
  | JC
  | K2P
  | K3P

def upperKimura (h : Character) : Prop :=
  h = (1, 0) ∨ h = (1, 1)

def modelEqualities (model : Model) (a : Spectrum) : Prop :=
  match model with
  | .JC => ∀ h k : Character, h ≠ 0 → k ≠ 0 → a h = a k
  | .K2P => ∀ h k : Character, upperKimura h → upperKimura k → a h = a k
  | .K3P => True

def allowed (model : Model) (ctmc : Bool) (a : Spectrum) : Prop :=
  positiveNormalized a ∧ unitBounded a ∧ modelEqualities model a ∧
  (∀ h j k : Character, h ≠ 0 → j ≠ 0 → k ≠ 0 → h ≠ j → h ≠ k → j ≠ k →
    a j + a k ≤ 1 + a h ∧ (ctmc = true → a j * a k ≤ a h))

def threePort (f A B : Spectrum) (g h t : Character) : ℝ :=
  A t * f h + B t * f g

def leftPair (f A B : Spectrum) : Spectrum :=
  fun h => A h + B h * f h

def rightPair (f A B : Spectrum) : Spectrum :=
  fun h => A h * f h + B h

def leftConnector (f A B : Spectrum) : Spectrum :=
  fun h => Real.sqrt (f h * leftPair f A B h / rightPair f A B h)

def rightConnector (f A B : Spectrum) : Spectrum :=
  fun h => Real.sqrt (f h * rightPair f A B h / leftPair f A B h)

def hybridConnector (f A B : Spectrum) : Spectrum :=
  fun h => Real.sqrt (leftPair f A B h * rightPair f A B h / f h)

def starMatch (f A B L R Z : Spectrum) : Prop :=
  positiveNormalized L ∧ positiveNormalized R ∧ positiveNormalized Z ∧
  ∀ g h t : Character, g + h + t = 0 → threePort f A B g h t = L g * R h * Z t

def localCriterion (f A B : Spectrum) : Prop :=
  f = identity ∨ ∃ s j k : Character, s ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
    s ≠ j ∧ s ≠ k ∧ j ≠ k ∧ f s = 1 ∧ f j = f k ∧ f j < 1 ∧
    A j * B k = A k * B j

def quartetTotal (a b A B : ℝ) : ℝ := A * b + B * a

def quartetProducts (a b A B : ℝ) : ℝ × ℝ × ℝ :=
  (a * (A*a*b+B), b * (A+B*a*b), a*b*(A*a+B*b))

/-- A weighted tree via its anchor-normalized edge-split system.
Eigenvalue tables outside the split system are identically one.
Every ordinary degree-suppressed tree has this representation. -/
structure TreeSplits (X : Type) [Fintype X] [DecidableEq X] (anchor : X) where
  sides : Finset (Finset X)
  nonempty : ∀ s ∈ sides, s.Nonempty
  noAnchor : ∀ s ∈ sides, anchor ∉ s
  compatible : ∀ s ∈ sides, ∀ t ∈ sides, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t
  terminalSplit : ∀ x : X,
    (if x = anchor then Finset.univ.erase anchor else {x}) ∈ sides

structure WeightedTree (X : Type) [Fintype X] [DecidableEq X] (anchor : X) extends
    TreeSplits X anchor where
  spectrum : Finset X → Spectrum
  missingIdentity : ∀ s ∉ sides, spectrum s = identity
  normalized : ∀ s ∈ sides, positiveNormalized (spectrum s)

def treeFourier {X : Type} [Fintype X] [DecidableEq X] {anchor : X}
    (u : WeightedTree X anchor) (labels : X → Character) : ℝ :=
  if (∑ x, labels x) = 0 then
    ∏ s ∈ u.sides, u.spectrum s (∑ x ∈ s, labels x)
  else 0

end BoundaryTrees
