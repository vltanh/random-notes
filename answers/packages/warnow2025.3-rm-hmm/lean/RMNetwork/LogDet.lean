module

public import Mathlib

@[expose] public section

namespace RMLogDet

open Filter MeasureTheory
open scoped BigOperators

abbrev Pair (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Triple (n : ℕ) := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}
abbrev Table (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

def triplePair {n : ℕ} (t : Triple n) (i : Fin 3) : Pair n :=
  if i = 0 then ⟨(t.1.1, t.1.2.1), t.2.1⟩
  else if i = 1 then ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩
  else ⟨(t.1.2.1, t.1.2.2), t.2.2⟩

inductive Shape where
  | cherry (pair : Fin 3)
  /-- The pair consists of the two leaves adjacent to the cycle vertices
      neighboring the root. The other leaf is opposite the root. -/
  | fourCycle (adjacentPair : Fin 3)
  deriving DecidableEq

noncomputable def readTriple (τ : ℝ) (d : Fin 3 → ℝ) : Option Shape := by
  classical
  exact
    if |d 1 - d 2| ≤ τ ∧ τ < |d 0 - d 1| ∧ τ < |d 0 - d 2| then
      some (.cherry 0)
    else if |d 0 - d 2| ≤ τ ∧ τ < |d 1 - d 0| ∧ τ < |d 1 - d 2| then
      some (.cherry 1)
    else if |d 0 - d 1| ≤ τ ∧ τ < |d 2 - d 0| ∧ τ < |d 2 - d 1| then
      some (.cherry 2)
    else if τ < |d 0 - d 1| ∧ τ < |d 0 - d 2| ∧ τ < |d 1 - d 2| then
      if d 0 < d 1 ∧ d 0 < d 2 then some (.fourCycle 0)
      else if d 1 < d 0 ∧ d 1 < d 2 then some (.fourCycle 1)
      else some (.fourCycle 2)
    else none

def probabilityTable {k : ℕ} (A : Table k) : Prop :=
  (∀ i h, 0 ≤ A i h) ∧ ∑ i, ∑ h, A i h = 1

def detConstant (k : ℕ) : ℝ :=
  (k : ℝ)^2 / ((k : ℝ) - 1)^(k - 1)

noncomputable def tolerance (L : ℕ) : ℝ :=
  1 / (⌈(L : ℝ) ^ ((1 : ℝ) / 4)⌉₊ : ℝ)

abbrev Loci (Ω : Type*) (size : ℕ → ℕ) (n k : ℕ) :=
  (j : ℕ) → Ω → Fin (size j) → Fin n → Fin k

def siteCount (size : ℕ → ℕ) (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, size j

noncomputable def effectiveCount (size : ℕ → ℕ) (L : ℕ) : ℝ :=
  (siteCount size L : ℝ)^2 / ∑ j ∈ Finset.range L, (size j : ℝ)^2

noncomputable def pooled {Ω : Type*} {size : ℕ → ℕ} {n k : ℕ}
    (locus : Loci Ω size n k) (L : ℕ) (ω : Ω) (e : Pair n) : Table k :=
  fun i h => (∑ j ∈ Finset.range L, ∑ s : Fin (size j),
    if locus j ω s e.1.1 = i ∧ locus j ω s e.1.2 = h then (1 : ℝ) else 0)
      / siteCount size L

def populationKey {n k : ℕ} (target : Pair n → Table k) (key : Triple n → Shape) : Prop :=
  ∀ t, readTriple 0 (fun j => (target (triplePair t j)).det) = some (key t)

def separated {n k : ℕ} (target : Pair n → Table k) (gap : ℝ) : Prop :=
  0 < gap ∧ ∀ (t : Triple n) (i j : Fin 3),
    let d := fun h => (target (triplePair t h)).det
    d i ≠ d j → gap ≤ |d i - d j|

noncomputable def estimate {Ω Topology : Type*} {size : ℕ → ℕ} {n k : ℕ}
    (locus : Loci Ω size n k) (decode : (Triple n → Option Shape) → Option Topology)
    (L : ℕ) (ω : Ω) : Option Topology :=
  decode (fun t => readTriple (tolerance L) (fun j => (pooled locus L ω (triplePair t j)).det))

def biasWithin {Ω : Type*} [MeasurableSpace Ω] {size : ℕ → ℕ} {n k : ℕ}
    (μ : Measure Ω) (locus : Loci Ω size n k) (target : Pair n → Table k)
    (L : ℕ) : Prop :=
  ∀ e i h, |(∫ ω, pooled locus L ω e i h ∂μ) - target e i h|
    ≤ tolerance L / (8 * detConstant k)

end RMLogDet

namespace RMLogDet

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Hadamard and the arithmetic–geometric mean inequality bound every
cofactor along the segment between two pooled probability tables. -/
theorem detError {k : ℕ} (alphabet : 2 ≤ k) (A A' : Table k)
    (hA : probabilityTable A) (hA' : probabilityTable A')
    (ε : ℝ) (close : ∀ i h, |A i h - A' i h| ≤ ε) :
    |A.det - A'.det| ≤ detConstant k * ε := by
  sorry

/-- Theorem 3, finite version. `populationKey` and `decodeCorrect` are
the triple order and combinatorial reconstruction inputs from
Allman–Baños–Rhodes. The bound allows arbitrary dependence within loci. -/
theorem finiteRecovery
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B L : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k) (positiveL : 0 < L)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ) (small : 2 * tolerance L < Δ)
    (bias : biasWithin μ locus target L) :
    (μ {ω | estimate locus decode L ω ≠ some truth}).toReal
      ≤ 2 * (n.choose 2 : ℝ) * (k : ℝ)^2
        * Real.exp (-(effectiveCount size L * (tolerance L)^2) / (32 * (detConstant k)^2)) := by
  sorry

/-- Theorem 3, strong version. Eventual bias control suffices for
eventually exact recovery on a single infinite sequence of loci. -/
theorem strongRecovery
    {Ω Topology : Type*} [MeasurableSpace Ω] {n k B : ℕ} {size : ℕ → ℕ}
    (taxa : 3 ≤ n) (alphabet : 2 ≤ k)
    (sizes : ∀ j, 1 ≤ size j ∧ size j ≤ B)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (locus : Loci Ω size n k) (meas : ∀ j, Measurable (locus j))
    (indep : iIndepFun (fun j ω => locus j ω) μ)
    (target : Pair n → Table k) (tables : ∀ e, probabilityTable (target e))
    (key : Triple n → Shape) (sourceKey : populationKey target key)
    (decode : (Triple n → Option Shape) → Option Topology) (truth : Topology)
    (decodeCorrect : decode (fun t => some (key t)) = some truth)
    (Δ : ℝ) (gap : separated target Δ)
    (bias : ∀ᶠ L in atTop, biasWithin μ locus target L) :
    ∀ᵐ ω ∂μ, ∀ᶠ L in atTop, estimate locus decode L ω = some truth := by
  sorry

end RMLogDet
