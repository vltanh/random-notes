import Mathlib

namespace LineageOrderDraft

open Finset
open scoped BigOperators

def rate (m : ℕ) : ℕ := m * (m - 1) / 2

def spineSizes (n : ℕ) : List ℕ :=
  (List.range (n.log2 + 1)).map (fun d => n / 2 ^ d)

def upperExposure (n : ℕ) : ℕ := (spineSizes n).sum

def lowerExposure (n s : ℕ) : ℕ :=
  ((spineSizes n).map (fun size => max 1 (s + size - n))).sum

/-- Full zero-event exponent. At depth d the residue classes have two sizes. -/
def fullExposure (n : ℕ) : ℕ :=
  ∑ d ∈ range (n.log2 + 1),
    (2 ^ d - n % 2 ^ d) * rate (n / 2 ^ d) +
      (n % 2 ^ d) * rate (n / 2 ^ d + 1)

def convolution (f g : ℕ → ℝ) (count : ℕ) : ℝ :=
  ∑ a ∈ range (count + 1), f a * g (count - a)

def insertMass (f h : ℕ → ℝ) (count : ℕ) : ℝ :=
  f count + (if 0 < count then h (count - 1) else 0) - h count

def killedKernel (transition : ℕ → ℕ → ℝ) (initial final : ℕ) : ℝ :=
  ((final : ℝ) * (final + 1)) / ((initial : ℝ) * (initial + 1)) *
    transition (initial + 1) (final + 1)

def passEdge (mass : ℕ → ℝ) (kernel : ℕ → ℕ → ℝ)
    (size count : ℕ) : ℝ :=
  ∑ initial ∈ Icc 1 size, mass initial * kernel initial count

def weightedSurvival {Sample : Type*} [Fintype Sample]
    (weight load : Sample → ℝ) : ℝ :=
  ∑ point, weight point * Real.exp (-load point)

def weightedTailGain {Left Right : Type*} [Fintype Left] [Fintype Right]
    (leftWeight : Left → ℝ) (rightWeight : Right → ℝ)
    (leftCount : Left → ℕ) (rightCount : Right → ℕ)
    (leftLoad : Left → ℝ) (rightLoad : Right → ℝ) (r : ℕ) : ℝ :=
  ∑ a, ∑ b, if leftCount a + rightCount b + 1 = r then
    leftWeight a * rightWeight b * (Real.exp (-leftLoad a) - Real.exp (-rightLoad b))
  else 0

def bernsteinWeight (coeff : ℕ → ℝ) (degree h : ℕ) : ℝ :=
  ∑ a ∈ range (h + 1), coeff a * (Nat.choose (degree - a) (h - a) : ℝ)

/-- Coefficients of the count transition in q = exp(-t). -/
def transitionCoeff : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | m + 1, final, power =>
      if final = 0 ∨ m + 1 < final then 0
      else if final = m + 1 then
        if power = rate (m + 1) then 1 else 0
      else
        let contribution := fun d =>
          (rate (m + 1) : ℝ) * transitionCoeff m final d /
            ((rate (m + 1) : ℝ) - d)
        if power < rate (m + 1) then contribution power
        else if power = rate (m + 1) then
          -(∑ d ∈ range (rate (m + 1)), contribution d)
        else 0

def transition (q : ℝ) (initial final : ℕ) : ℝ :=
  ∑ d ∈ range (rate initial + 1), transitionCoeff initial final d * q ^ d

/-- Fuel makes the halving recursion structural. The two masses are F and H. -/
def balancedMassAux (q : ℝ) : ℕ → ℕ → ℕ → ℝ × ℝ
  | 0, _, _ => (0, 0)
  | fuel + 1, size, count =>
    if size = 0 ∨ count = 0 ∨ size < count then (0, 0)
    else if size = 1 then (1, q)
    else
      let a := size / 2
      let b := (size + 1) / 2
      let f := fun n s => (balancedMassAux q fuel n s).1
      let h := fun n s => (balancedMassAux q fuel n s).2
      (passEdge (convolution (f a) (f b)) (transition q) size count,
       passEdge (convolution (h a) (f b)) (killedKernel (transition q)) size count)

def balancedMass (q : ℝ) (size count : ℕ) : ℝ × ℝ :=
  balancedMassAux q size size count

def ordinaryMass (q : ℝ) (size count : ℕ) : ℝ := (balancedMass q size count).1

def tagSurvivalMass (q : ℝ) (size count : ℕ) : ℝ := (balancedMass q size count).2

end LineageOrderDraft
