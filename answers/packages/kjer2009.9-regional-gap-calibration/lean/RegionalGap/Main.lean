import Mathlib

open scoped BigOperators

noncomputable section

namespace RegionalGap

def absDifference (u v : ℕ) : ℕ := (u - v) + (v - u)

def geometricMass (q : ℝ) (u : ℕ) : ℝ := (1 - q) * q ^ u

def differenceMass (q : ℝ) (d : ℕ) : ℝ := ((1 - q) / (1 + q)) * q ^ d

def rawFit (m : ℝ) : ℝ := m / (1 + Real.sqrt (1 + m ^ 2))

def clampedFit (lo hi m : ℝ) : ℝ := min hi (max lo (rawFit m))

def cost (base gap : ℝ) (lambda : ℝ) : ℝ := base + lambda * gap

abbrev PairAlignment (α : Type) := List (Option α × Option α)
abbrev Alignment (k : ℕ) (α : Type) := List (Fin k → Option α)

def ungapped {k : ℕ} {α : Type} (A : Alignment k α) (i : Fin k) : List α :=
  A.filterMap (fun C => C i)

def pairValid {α : Type} (P : PairAlignment α) (a b : List α) : Prop :=
  P.filterMap Prod.fst = a ∧ P.filterMap Prod.snd = b ∧
    ∀ z ∈ P, z.1 ≠ none ∨ z.2 ≠ none

def projection {k : ℕ} {α : Type} (A : Alignment k α) (i j : Fin k) :
    PairAlignment α :=
  A.filterMap (fun C =>
    match C i, C j with
    | none, none => none
    | a, b => some (a, b))

def upperRank {n : ℕ} (score : Fin n → ℤ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => score i ≤ score j)).card

end RegionalGap
