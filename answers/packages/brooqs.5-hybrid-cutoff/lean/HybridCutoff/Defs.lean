module

public import Mathlib

set_option autoImplicit false

@[expose] public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace HybridCutoff

abbrev Pair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

def endpoints {d : ℕ} (e : Pair d) : Finset (Fin d) := {e.val.1, e.val.2}

structure Cycle (d : ℕ) where
  hybrid : Fin d
  rootSide : Option (Fin d)
  left : List (Fin d)
  right : List (Fin d)
  age : Fin d → ℝ
  sourceAge : ℝ
  rootSideAge : ℝ

def cycleOrder {d : ℕ} (C : Cycle d) : List (Fin d) :=
  C.rootSide.toList ++ C.left ++ [C.hybrid] ++ C.right.reverse

def Valid {d : ℕ} (C : Cycle d) : Prop :=
  4 ≤ d ∧ (cycleOrder C).Nodup ∧ (cycleOrder C).toFinset = Finset.univ ∧
  0 < C.age C.hybrid ∧ C.age C.hybrid < C.sourceAge ∧
  (∀ a ∈ C.left ++ C.right, C.age C.hybrid < C.age a ∧ C.age a < C.sourceAge) ∧
  C.left.Pairwise (fun a b => C.age b < C.age a) ∧
  C.right.Pairwise (fun a b => C.age b < C.age a) ∧
  (C.rootSide = none → C.left ≠ [] ∧ C.right ≠ []) ∧
  (C.rootSide.isSome = true → C.sourceAge < C.rootSideAge)

noncomputable def cutoff {d : ℕ} (C : Cycle d) (e : Pair d) : ℝ := by
  classical
  exact
    let i := e.val.1
    let j := e.val.2
    if C.rootSide = some i ∨ C.rootSide = some j then C.rootSideAge
    else if i = C.hybrid then C.age j
    else if j = C.hybrid then C.age i
    else if (i ∈ C.left ↔ j ∈ C.left) then max (C.age i) (C.age j)
    else C.sourceAge

noncomputable def nearExtreme {d : ℕ} (S : Finset (Pair d)) (cut : Pair d → ℝ)
    (tol : ℝ) (top : Bool) : Finset (Pair d) := by
  classical
  exact S.filter fun e =>
    ∀ f ∈ S, if top then cut f ≤ cut e + tol else cut e ≤ cut f + tol

def incident {d : ℕ} (S : Finset (Pair d)) : Finset (Fin d) :=
  S.biUnion endpoints

noncomputable def asSingleton {α : Type*} (S : Finset α) : Option α :=
  if S.card = 1 then S.toList.head? else none

def neighbors {d : ℕ} (cyclic : List (Fin d)) (a b : Fin d) : Prop :=
  ∃ (k : ℕ) (x y : Fin d),
    cyclic[k]? = some x ∧ cyclic[(k+1) % cyclic.length]? = some y ∧
      ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

noncomputable def completeBipartite {d : ℕ} (vertices : Finset (Fin d))
    (edges : Finset (Pair d)) : Prop :=
  ∃ L R : Finset (Fin d), L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L ∪ R = vertices ∧
    edges = Finset.univ.filter (fun p =>
      (p.val.1 ∈ L ∧ p.val.2 ∈ R) ∨ (p.val.2 ∈ L ∧ p.val.1 ∈ R))

noncomputable def starCenter {d : ℕ} (V : Finset (Fin d)) (E : Finset (Pair d)) :
    Option (Fin d) := by
  classical
  exact asSingleton (V.filter fun a =>
    E = Finset.univ.filter fun e => endpoints e ⊆ V ∧ a ∈ endpoints e)

noncomputable def decode {d : ℕ} (cyclic : List (Fin d)) (est : Pair d → ℝ) (tol : ℝ) :
    Option (Fin d × Option (Fin d)) := by
  classical
  let V : Finset (Fin d) := Finset.univ
  let E := nearExtreme Finset.univ est tol true
  match asSingleton (V \ incident E) with
  | some h =>
    exact if completeBipartite (V.erase h) E then some (h, none) else none
  | none =>
    match starCenter V E with
    | none => exact none
    | some a =>
      let inner : Finset (Pair d) := Finset.univ.filter fun e => a ∉ endpoints e
      let F := nearExtreme inner est tol true
      match asSingleton ((V.erase a) \ incident F) with
      | some h =>
        exact if completeBipartite ((V.erase a).erase h) F then some (h, some a) else none
      | none =>
        match starCenter (V.erase a) F, asSingleton (nearExtreme inner est tol false) with
        | some _, some e =>
          exact (asSingleton ((endpoints e).filter (neighbors cyclic a))).map fun h => (h, some a)
        | _, _ => exact none

def SeparatedValues {d : ℕ} (X : Pair d → ℝ) (gap : ℝ) : Prop :=
  ∀ e f, X e ≠ X f → gap ≤ |X e - X f|

def LowerEndpoint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (lo : ℝ) : Prop :=
  (∀ a < lo, μ {ω | X ω ≤ a} = 0) ∧ (∀ b > lo, 0 < μ {ω | X ω ≤ b})

noncomputable def observedLogCF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R T : Ω → ℝ) (s : ℝ) : ℂ :=
  ∫ x, Complex.exp ((s : ℂ) * Complex.I * (Real.log (R x * T x) : ℂ)) ∂μ

def HasExpMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Integrable (fun x => Real.exp (c * T x)) μ

noncomputable def IsTrimmedValue {n : ℕ} (B : ℕ) (sample : Fin n → ℝ) (v : ℝ) : Prop :=
  (Finset.univ.filter (fun i => sample i < v)).card ≤ B ∧
  B+1 ≤ (Finset.univ.filter (fun i => sample i ≤ v)).card

noncomputable def binomialTail (n B : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2*B+1), (n.choose k : ℝ) * q^k * (1-q)^(n-k)

end HybridCutoff
