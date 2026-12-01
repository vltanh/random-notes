import FourCycleCalibration.TriangleDefs

set_option autoImplicit false

namespace FourCycleCalibration

def quartetStarLaw (p : Leaf → ℝ) (s₀ s₁ s₂ s₃ : Bit) : ℝ :=
  ∑ r : Bit, (1/2 : ℝ)*cfnKernel (p 0) r s₀*cfnKernel (p 1) r s₁*
    cfnKernel (p 2) r s₂*cfnKernel (p 3) r s₃

def triangleStarPendants (a b c e g : ℝ) (p : Leaf → ℝ) : Leaf → ℝ :=
  ![p 0*e*triangleU a b c g, p 1*e*triangleV a b c g, p 2, p 3]

def swapMiddlePendants (p : Leaf → ℝ) : Leaf → ℝ := ![p 0,p 2,p 1,p 3]

def positiveStarScale (α : Leaf → ℝ) : ℝ := (1+max (α 0) (α 1))/2
def positiveStarR (t : ℝ) : ℝ := (1+t)^2/(2*(1+t^2))
def positiveStarE (t : ℝ) : ℝ := 4*t/(1+t)^2
def positiveStarPendants (t : ℝ) (α : Leaf → ℝ) : Leaf → ℝ :=
  ![α 0/t,α 1/t,α 2,α 3]

def positiveStarTriangleLaw (α : Leaf → ℝ) : Bit → Bit → Bit → Bit → ℝ :=
  let t := positiveStarScale α
  triangleLaw (t^2) (positiveStarR t) (positiveStarR t) (positiveStarE t)
    (1/2) (positiveStarPendants t α)

def positiveStarSwappedLaw (α : Leaf → ℝ) : Bit → Bit → Bit → Bit → ℝ :=
  swapMiddleLaw (positiveStarTriangleLaw (swapMiddlePendants α))

/-- All parameters of the triangle realization, including both root fidelities.
    The two reticulation fidelities both equal the entry at index 1. -/
def positiveStarParameters (α : Leaf → ℝ) : Fin 10 → ℝ :=
  let t := positiveStarScale α
  ![t^2, positiveStarR t, positiveStarE t, 1/2,
    α 0/t,α 1/t,α 2,α 3,t,t]

def fullCollisionPendants : Leaf → ℝ := ![4/5,4/5,1/10,1/10]

def fullCollisionLaw : Bit → Bit → Bit → Bit → ℝ :=
  triangleLaw (1/64) (64/65) (64/65) (1/4) (1/2) fullCollisionPendants

def fullCollisionSwappedLaw : Bit → Bit → Bit → Bit → ℝ :=
  swapMiddleLaw fullCollisionLaw

def fullCollisionStarLaw : Bit → Bit → Bit → Bit → ℝ :=
  quartetStarLaw (fun _ => 1/10)

def fullCollisionParameters : Fin 8 → ℝ :=
  ![1/64,64/65,1/4,1/2,4/5,1/10,1/8,1/8]

def alignmentLikelihood {k : ℕ} (L : Bit → Bit → Bit → Bit → ℝ)
    (data : Fin k → Leaf → Bit) : ℝ :=
  ∏ j : Fin k, L (data j 0) (data j 1) (data j 2) (data j 3)

end FourCycleCalibration
