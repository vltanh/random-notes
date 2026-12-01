import FourCycleCalibration.ParityDefs

set_option autoImplicit false

namespace FourCycleCalibration

/-- A triangle A-B-C with reticulation C, followed by the edge C-H and
    the cherry with leaves 2 and 3. The hidden root A is uniform. The
    inheritance probability `g` selects B-C; its complement selects A-C.
    The four pendant fidelities are `p 0`, `p 1`, `p 2`, `p 3`. -/
def triangleLaw (a b c e g : ℝ) (p : Leaf → ℝ)
    (s₀ s₁ s₂ s₃ : Bit) : ℝ :=
  ∑ u₀ : Bit, ∑ u₁ : Bit, ∑ u₂ : Bit, ∑ h : Bit,
    (1/2 : ℝ)*cfnKernel a u₀ u₁*
      (g*cfnKernel b u₁ u₂+(1-g)*cfnKernel c u₀ u₂)*
      cfnKernel e u₂ h*cfnKernel (p 0) u₀ s₀*cfnKernel (p 1) u₁ s₁*
      cfnKernel (p 2) h s₂*cfnKernel (p 3) h s₃

def lawCorrelation (L : Bit → Bit → Bit → Bit → ℝ) (i : Pair) : ℝ :=
  ∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
    if ![s₀,s₁,s₂,s₃] (pairs i).1 = ![s₀,s₁,s₂,s₃] (pairs i).2 then
      L s₀ s₁ s₂ s₃ else -L s₀ s₁ s₂ s₃

def lawPairMarginal (L : Bit → Bit → Bit → Bit → ℝ)
    (i : Pair) (x y : Bit) : ℝ :=
  ∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
    if ![s₀,s₁,s₂,s₃] (pairs i).1 = x ∧
        ![s₀,s₁,s₂,s₃] (pairs i).2 = y then L s₀ s₁ s₂ s₃ else 0

def triangleU (a b c g : ℝ) : ℝ := g*a*b+(1-g)*c
def triangleV (a b c g : ℝ) : ℝ := g*b+(1-g)*a*c

def triangleCorrelations (a b c e g : ℝ) (p : Leaf → ℝ) : Pair → ℝ :=
  ![p 0*p 1*a, p 0*e*p 2*triangleU a b c g,
    p 0*e*p 3*triangleU a b c g, p 1*e*p 2*triangleV a b c g,
    p 1*e*p 3*triangleV a b c g, p 2*p 3]

/-- Relabel old leaves (0,2,1,3) as new leaves (0,1,2,3). -/
def swapMiddleLaw (L : Bit → Bit → Bit → Bit → ℝ)
    (s₀ s₁ s₂ s₃ : Bit) : ℝ := L s₀ s₂ s₁ s₃

def swapMiddlePair : Pair → Pair := ![1,0,2,3,5,4]

def triangleWitnessPendants : Leaf → ℝ := ![6/7,6/7,1/10,1/10]

def triangleWitnessLaw : Bit → Bit → Bit → Bit → ℝ :=
  triangleLaw (1/144) (28/29) (28/29) (6/7) (1/2) triangleWitnessPendants

def sunletWitnessLaw : Bit → Bit → Bit → Bit → ℝ :=
  swapMiddleLaw (mixtureLaw (1/7) (1/7) (7/25) (7/25) (1/2) (fun _ => 1/2))

def triangleWitnessCorrelations : Pair → ℝ := lawCorrelation triangleWitnessLaw
def sunletWitnessCorrelations : Pair → ℝ := lawCorrelation sunletWitnessLaw

def collisionCorrelations : Pair → ℝ := ![1/196,1/28,1/28,1/28,1/28,1/100]

/-- The positive fidelities used by either rooted witness, including
    1/12,1/12 for the triangle root and 1/2,2/7 for the sunlet root. -/
def collisionParameters : Fin 10 → ℝ :=
  ![1/144,28/29,6/7,1/2,1/10,1/7,7/25,1/12,2/7,1/2]

end FourCycleCalibration
