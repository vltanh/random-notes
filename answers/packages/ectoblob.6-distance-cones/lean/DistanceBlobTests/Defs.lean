import Mathlib

namespace DistanceBlobTests

def cutDiscrepancy (gap x y : ℝ) : ℝ :=
  max (|x-y|/2) (max (gap-min x y) 0)

def tableErrorRadius (k sigma discrepancy : ℝ) : ℝ :=
  sigma / k * (1-Real.exp (-discrepancy/4))

def logContrastError (k sigma err : ℝ) : ℝ :=
  -4 * Real.log (1-k*err/sigma)

end DistanceBlobTests
