import Mathlib

open scoped BigOperators

namespace CherryReuseDraft

abbrev Weights (I : Type*) := I → I → ℝ

noncomputable def quadratic {I : Type*} [Fintype I]
    (A : Weights I) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

noncomputable def liftedEntry {I P : Type*} [DecidableEq I]
    (parent : I → P) (weight : I → ℝ) (base : Weights P)
    (addDiagonal : I → ℝ) : Weights I :=
  fun i j => weight i * weight j * base (parent i) (parent j) +
    if i = j then addDiagonal i else 0

noncomputable def rowRepair {I : Type*} [DecidableEq I] [Fintype I]
    (deficit : I → ℝ) : Weights I :=
  let count : ℝ := Fintype.card I
  fun i j => if i = j then deficit i else
    -(deficit i + deficit j) / (count-2) +
      (∑ k, deficit k) / ((count-1)*(count-2))

noncomputable def warmEntry {I : Type*}
    (lambda : ℝ) (average repair baseline : Weights I) : Weights I :=
  fun i j => lambda * (average i j + repair i j) + (1-lambda) * baseline i j

end CherryReuseDraft
