import FourCycleCalibration.DNADefs

set_option autoImplicit false

namespace FourCycleCalibration

def bitSign (s : Bit) : ℝ := if s = 0 then 1 else -1

def siteSign (s₀ s₁ s₂ s₃ : Bit) : ℝ :=
  bitSign s₀*bitSign s₁*bitSign s₂*bitSign s₃

def fourMoment (L : Bit → Bit → Bit → Bit → ℝ) : ℝ :=
  ∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
    siteSign s₀ s₁ s₂ s₃*L s₀ s₁ s₂ s₃

def oddMass (L : Bit → Bit → Bit → Bit → ℝ) : ℝ :=
  ∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
    if siteSign s₀ s₁ s₂ s₃ = -1 then L s₀ s₁ s₂ s₃ else 0

def fourthCore (a b c d g : ℝ) : ℝ := g*a*c+(1-g)*b*d

def parityScore (m x y z : ℝ) : ℝ := m-maximum3 x y z

def parityCertificate (η m x y z : ℝ) : Prop := 6*η < parityScore m x y z

end FourCycleCalibration
