import Mathlib

/-! Draft finite-model statements for procov.3. -/

open Finset Matrix
open scoped BigOperators

namespace CovarionGradients

abbrev Square (H : Type) := Matrix H H ℝ

variable {H A P C : Type} [Fintype H] [Fintype A] [Fintype P] [Fintype C]
  [DecidableEq H] [DecidableEq A]

noncomputable def matrixExp (b : Square H) : Square H :=
  ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • b ^ n

noncomputable def frechet (b direction : Square H) : Square H :=
  ∑' n : ℕ, (((n+1).factorial : ℝ)⁻¹) •
    (∑ j ∈ range (n+1), b^j * direction * b^(n-j))

def dot (left right : H → ℝ) : ℝ := ∑ i, left i * right i

def outer (left right : H → ℝ) : Square H :=
  fun i j => left i * right j

def frobenius (left right : Square H) : ℝ :=
  ∑ i, ∑ j, left i j * right i j

noncomputable def logLikelihood (counts : P → ℝ) (w : C → ℝ) (l : P → C → ℝ) : ℝ :=
  ∑ p, counts p * Real.log (∑ c, w c * l p c)

noncomputable def responsibility (w : C → ℝ) (l : P → C → ℝ) (p : P) (c : C) : ℝ :=
  w c * l p c / (∑ j, w j * l p j)

noncomputable def softmax (beta : C → ℝ) (c : C) : ℝ :=
  Real.exp (beta c) / ∑ j, Real.exp (beta j)

noncomputable def block (switching : Square H) (multipliers : H → ℝ) (tau lambda : ℝ) : Square H :=
  tau • (switching + lambda • diagonal multipliers)

noncomputable def pooling (weight : P → ℝ) (sister child : P → H → ℝ) : Square H :=
  ∑ p, weight p • outer (sister p) (child p)

noncomputable def patternBlockScore (b : Square H) (weights : P → ℝ)
    (outside inside : P → H → ℝ) (direction : Square H) : ℝ :=
  ∑ p, weights p * dot (outside p) (mulVec (frechet b direction) (inside p))

noncomputable def adjointBlock (b statistic : Square H) : Square H :=
  frechet b.transpose statistic

noncomputable def switchGradient (tau : ℝ) (finished : A → Square H) : Square H :=
  tau • ∑ a, finished a

noncomputable def multiplierGradient (tau : ℝ) (eigenvalues : A → ℝ) (finished : A → Square H) :
    H → ℝ :=
  fun i => tau * ∑ j, eigenvalues j * finished j i i

noncomputable def timeGradient (s : Square H) (d : H → ℝ) (eigenvalues : A → ℝ)
    (finished : A → Square H) : ℝ :=
  ∑ j, frobenius (finished j) (s + eigenvalues j • diagonal d)

def rowRateDirection (i j : H) : Square H :=
  fun u v => (if u = i ∧ v = j then 1 else 0) - (if u = i ∧ v = i then 1 else 0)

theorem frechet_exponential_derivative (b d : Square H) :
    HasDerivAt (fun t : ℝ => matrixExp (b + t • d)) (frechet b d) 0 := by
  sorry

theorem frechet_adjoint (b statistic direction : Square H) :
    frobenius statistic (frechet b direction) =
      frobenius (adjointBlock b statistic) direction := by
  sorry

theorem sum_sites_before_adjoint (b : Square H) (weights : P → ℝ)
    (outside inside : P → H → ℝ) (direction : Square H) :
    patternBlockScore b weights outside inside direction =
      frobenius (adjointBlock b (pooling weights outside inside)) direction := by
  sorry

theorem block_parameter_gradient (s : Square H) (d : H → ℝ) (time : ℝ)
    (eigen : A → ℝ) (weights : P → ℝ) (outside inside : A → P → H → ℝ)
    (switchDirection : Square H) (multiplierDirection : H → ℝ) (timeDirection : ℝ) :
    let blocks := fun a => block s d time (eigen a)
    let adjoints := fun a => adjointBlock (blocks a) (pooling weights (outside a) (inside a))
    (∑ j, patternBlockScore (blocks j) weights (outside j) (inside j)
      (time • (switchDirection + eigen j • diagonal multiplierDirection) +
        timeDirection • (s + eigen j • diagonal d))) =
    frobenius (switchGradient time adjoints) switchDirection +
      dot (multiplierGradient time eigen adjoints) multiplierDirection +
      timeGradient s d eigen adjoints * timeDirection := by
  sorry

theorem off_diagonal_rate_gradient (s : Square H) (i j : H) (hij : i ≠ j) :
    frobenius s (rowRateDirection i j) = s i j - s i i := by
  sorry

theorem logit_gradient [DecidableEq C] (counts : P → ℝ) (beta : C → ℝ) (l : P → C → ℝ)
    (hl : ∀ p c, 0 < l p c) (c : C) :
    HasDerivAt (fun t : ℝ => logLikelihood counts
      (softmax (fun j => beta j + if j = c then t else 0)) l)
      (∑ p, counts p * (responsibility (softmax beta) l p c - softmax beta c)) 0 := by
  sorry

theorem scale_invariance (s : Square H) (sigma rho b : ℝ) (hb : b ≠ 0) :
    ((sigma / b) * (b * rho)) • s = (sigma * rho) • s := by
  sorry

end CovarionGradients
