import FourCycleCalibration.Defs

set_option autoImplicit false

namespace FourCycleCalibration

/-- Four DNA states labelled by the two-bit group. -/
abbrev DNABase := Bit × Bit

/-- The three nontrivial binary characters; the last is bit parity. -/
def dnaProjection (j : Fin 3) (x : DNABase) : Bit :=
  ![x.1, x.2, if x.1 = x.2 then 0 else 1] j

/-- Kimura group-based transition probabilities for increments 00, 01, 10, 11. -/
def k3Kernel (w : Fin 4 → ℝ) (x y : DNABase) : ℝ :=
  if x.1 = y.1 then (if x.2 = y.2 then w 0 else w 1)
  else (if x.2 = y.2 then w 2 else w 3)

def k3Fidelity (w : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![w 0+w 1-w 2-w 3, w 0+w 2-w 1-w 3, w 0+w 3-w 1-w 2]

def jcKernel (ρ : ℝ) (x y : DNABase) : ℝ :=
  if x = y then (1+3*ρ)/4 else (1-ρ)/4

def jcWeights (ρ : ℝ) : Fin 4 → ℝ :=
  ![(1+3*ρ)/4,(1-ρ)/4,(1-ρ)/4,(1-ρ)/4]

/-- Mismatch probability in a uniform-root JC pair marginal. -/
def jcMismatch (ρ : ℝ) : ℝ :=
  ∑ x : DNABase, ∑ y : DNABase,
    if x = y then 0 else (1/4 : ℝ)*jcKernel ρ x y

def cfnDistance (ρ : ℝ) : ℝ := -Real.log ρ/2

def jcDistance (h : ℝ) : ℝ := -(3/4 : ℝ)*Real.log (1-(4/3 : ℝ)*h)

def jcLowerGap (x y z : ℝ) : ℝ :=
  (3/4 : ℝ)*(Real.log (max x y)-Real.log (min x y))

def jcUpperGap (x y z : ℝ) : ℝ :=
  (3/4 : ℝ)*(Real.log (min x y)-Real.log z)

end FourCycleCalibration
