import Mathlib

set_option autoImplicit false

namespace FourCycleCalibration

abbrev Bit := Fin 2
abbrev Leaf := Fin 4
abbrev Pair := Fin 6

def pairs : Pair → Leaf × Leaf := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def cfnKernel (t : ℝ) (x y : Bit) : ℝ :=
  if x = y then (1+t)/2 else (1-t)/2

/-- Displayed path A-B-C-D, with the uniform root placed at B by reversibility. -/
def tree1Law (a b c : ℝ) (p : Leaf → ℝ) (s₀ s₁ s₂ s₃ : Bit) : ℝ :=
  ∑ u₀ : Bit, ∑ u₁ : Bit, ∑ u₂ : Bit, ∑ u₃ : Bit,
    (1/2 : ℝ)*cfnKernel a u₁ u₀*cfnKernel b u₁ u₂*cfnKernel c u₂ u₃*
      cfnKernel (p 0) u₀ s₀*cfnKernel (p 1) u₁ s₁*
      cfnKernel (p 2) u₂ s₂*cfnKernel (p 3) u₃ s₃

/-- Displayed path D-A-B-C. -/
def tree2Law (a b d : ℝ) (p : Leaf → ℝ) (s₀ s₁ s₂ s₃ : Bit) : ℝ :=
  ∑ u₀ : Bit, ∑ u₁ : Bit, ∑ u₂ : Bit, ∑ u₃ : Bit,
    (1/2 : ℝ)*cfnKernel a u₁ u₀*cfnKernel b u₁ u₂*cfnKernel d u₀ u₃*
      cfnKernel (p 0) u₀ s₀*cfnKernel (p 1) u₁ s₁*
      cfnKernel (p 2) u₂ s₂*cfnKernel (p 3) u₃ s₃

def mixtureLaw (a b c d g : ℝ) (p : Leaf → ℝ) (s₀ s₁ s₂ s₃ : Bit) : ℝ :=
  g*tree1Law a b c p s₀ s₁ s₂ s₃ + (1-g)*tree2Law a b d p s₀ s₁ s₂ s₃

def literalCorrelation (a b c d g : ℝ) (p : Leaf → ℝ) (i : Pair) : ℝ :=
  ∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
    if ![s₀,s₁,s₂,s₃] (pairs i).1 = ![s₀,s₁,s₂,s₃] (pairs i).2 then
      mixtureLaw a b c d g p s₀ s₁ s₂ s₃
    else -mixtureLaw a b c d g p s₀ s₁ s₂ s₃

def correlations (a b c d g : ℝ) (p : Leaf → ℝ) : Pair → ℝ :=
  ![p 0*p 1*a, p 0*p 2*a*b, p 0*p 3*(g*a*b*c+(1-g)*d),
    p 1*p 2*b, p 1*p 3*(g*b*c+(1-g)*a*d),
    p 2*p 3*(g*c+(1-g)*a*b*d)]

def pairProducts (r : Pair → ℝ) : Fin 3 → ℝ := ![r 0*r 5,r 2*r 3,r 1*r 4]
def pendantFactor (p : Leaf → ℝ) : ℝ := p 0*p 1*p 2*p 3

def X (a b c d g : ℝ) : ℝ := g*a*c+(1-g)*a^2*b*d
def Y (a b c d g : ℝ) : ℝ := g*a*b^2*c+(1-g)*b*d
def Z (a b c d g : ℝ) : ℝ := g*a*b^2*c+(1-g)*a^2*b*d

def lowerGap (x y z : ℝ) : ℝ := (Real.log (max x y)-Real.log (min x y))/2
def upperGap (x y z : ℝ) : ℝ := (Real.log (min x y)-Real.log z)/2

inductive QuartetDecision where
  | cycle
  | treeX
  | treeY
  | allThree
  deriving DecidableEq, Repr

/-- Literal Algorithm 2 decision when z is the smallest correlation product.
X labels 01|23, Y labels 03|12, and the cycle excludes 02|13. -/
noncomputable def sourceDecision (x y z : ℝ) : QuartetDecision := by
  classical
  exact if lowerGap x y z = upperGap x y z then .allThree
    else if upperGap x y z < lowerGap x y z then
      if x < y then .treeY else .treeX
    else .cycle

def symmetricBoundary (q g : ℝ) : ℝ := g^2*(1-q^2)+q^2*(3*g-1)

def minimum3 (x y z : ℝ) : ℝ := min x (min y z)
def maximum3 (x y z : ℝ) : ℝ := max x (max y z)
def middle3 (x y z : ℝ) : ℝ := max (min x y) (min (max x y) z)
def cycleGap (x y z : ℝ) : ℝ := middle3 x y z-minimum3 x y z

def cycleCertificate (η x y z : ℝ) : Prop := 8*η < cycleGap x y z

noncomputable def finiteRisk {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then μ ω else 0

end FourCycleCalibration
