import Mathlib

namespace PalmRadialDraft

open scoped BigOperators

abbrev RealKernel := ℝ → ℝ

noncomputable def RadialKernel (sigma power r : ℝ) : ℝ :=
  Real.exp (-Real.rpow (r / sigma) power)

noncomputable def Envelope (a sigma power r : ℝ) : ℝ :=
  RadialKernel sigma power (max (r - a) 0)

noncomputable def StarNormalizer (d : Nat) (volume sigma power : ℝ) : ℝ :=
  (d : ℝ) * volume * sigma ^ d * Real.Gamma ((d : ℝ) / power) / power

noncomputable def EnvelopeMass (d : Nat) (a sigma power : ℝ) : ℝ :=
  a ^ d / (d : ℝ) +
    ∑ k ∈ Finset.range d,
      ((d - 1).choose k : ℝ) * a ^ (d - 1 - k) *
        sigma ^ (k + 1) * Real.Gamma ((k + 1 : ℝ) / power) / power

noncomputable def QuotientGram {d : Nat} (w : Fin (d + 1) → ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j =>
    (if i = j then (w i.castSucc : ℝ) else 0) -
      (w i.castSucc : ℝ) * (w j.castSucc : ℝ) / (∑ k, (w k : ℝ))

noncomputable def HistoryMass {X : Type*} [DecidableEq X] :
    ℕ → Finset (Finset X) → ℝ
  | 0, p => if p.card = 1 then 1 else 0
  | k + 1, p =>
    (∑ a ∈ p, ∑ b ∈ p.erase a,
      Real.sqrt ((a ∪ b).card : ℝ) *
        HistoryMass k (insert (a ∪ b) ((p.erase a).erase b))) / 2

noncomputable def WeightedHistories (n : Nat) : ℝ :=
  HistoryMass (n - 1) ((Finset.univ : Finset (Fin n)).image fun i => {i})

end PalmRadialDraft
