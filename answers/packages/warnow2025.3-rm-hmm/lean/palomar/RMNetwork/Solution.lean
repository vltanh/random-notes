module

public import RMNetwork.Main
public import RMNetwork.LogDet

@[expose] public section

open RMNetwork
namespace RMNetworkChallenge

/-- Theorem 1. Identification by the law of one block of the specified length. -/
theorem blockIdentifies {n r t q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (block : ∀ w : Word n q (blockLength n),
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') := by
  exact RMNetwork.blockIdentifies taxa alphabet N M hN hM μ p μ' p' params params' block

/-- Theorem 2. Pointwise consistency of the rational finite-grid estimator. -/
theorem gridConsistent {n r q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (hN : N.Valid) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (complete : Exhaustive candidates)
    (fallback : Candidate n) :
    Filter.Tendsto (successMass N μ p candidates fallback) Filter.atTop (nhds 1) := by
  exact RMNetwork.gridConsistent taxa alphabet N hN μ p params candidates complete fallback

/-- The valid candidate family is exhaustively enumerable. -/
theorem finiteCandidates (n : ℕ) (taxa : 2 ≤ n) :
    ∃ candidates : List (Candidate n), Exhaustive candidates := by
  exact RMNetwork.finiteCandidates n taxa

/-- Counting stage-grid-topology evaluations. Each model probability evaluation
has fixed arithmetic dimension at fixed n and q, as in Theorem 2. -/
theorem evaluationBound {n : ℕ} (candidates : List (Candidate n)) (s : ℕ) :
    (stageSchedule s candidates).length *
        (s+1)^2 ≤ s * (s+1)^2 * candidates.length := by
  exact RMNetwork.evaluationBound candidates s

end RMNetworkChallenge

namespace RMNetworkChallenge

open Filter MeasureTheory ProbabilityTheory RMLogDet
open scoped BigOperators

/-- Hadamard and the arithmetic–geometric mean inequality bound every
cofactor along the segment between two pooled probability tables. -/
theorem detError {k : ℕ} (alphabet : 2 ≤ k) (A A' : Table k)
    (hA : probabilityTable A) (hA' : probabilityTable A')
    (ε : ℝ) (close : ∀ i h, |A i h - A' i h| ≤ ε) :
    |A.det - A'.det| ≤ detConstant k * ε := by
  exact RMLogDet.detError alphabet A A' hA hA' ε close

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
  exact RMLogDet.finiteRecovery taxa alphabet positiveL sizes μ locus meas indep
    target tables key sourceKey decode truth decodeCorrect Δ gap small bias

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
  exact RMLogDet.strongRecovery taxa alphabet sizes μ locus meas indep
    target tables key sourceKey decode truth decodeCorrect Δ gap bias

end RMNetworkChallenge
