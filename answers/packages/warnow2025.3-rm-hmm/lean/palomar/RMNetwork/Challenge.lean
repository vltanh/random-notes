module

public import Mathlib

/-! The finite model uses actual spanning-tree edges, including edges
incident to degree-two vertices. Each reticulation parent choice has one
hidden binary coordinate. The targets assert identification by a fixed
block law and consistency of rational finite-grid fitting when the
reticulation count and both probabilities are unknown. -/

@[expose] public section

namespace RMNetwork

open scoped BigOperators

abbrev Vertex (n r : ℕ) := Fin (2*n + 2*r - 1)
abbrev Choice (r : ℕ) := Fin r → Bool
abbrev Pattern (n q : ℕ) := Fin n → Fin q

structure Network (n r : ℕ) where
  root : Vertex n r
  arcs : Finset (Vertex n r × Vertex n r)
  leaf : Fin n ↪ Vertex n r
  retic : Fin r ↪ Vertex n r
  parent : Fin r → Bool → Vertex n r

def Network.arc {n r : ℕ} (N : Network n r) (u v : Vertex n r) : Prop :=
  (u,v) ∈ N.arcs

def Network.indegree {n r : ℕ} (N : Network n r) (v : Vertex n r) : ℕ :=
  (N.arcs.filter fun uv => uv.2 = v).card

def Network.outdegree {n r : ℕ} (N : Network n r) (v : Vertex n r) : ℕ :=
  (N.arcs.filter fun uv => uv.1 = v).card

/-- A rooted binary tree-child network with no reticulation child of the root.
The ordered parent fields name the two incoming arcs at each reticulation. -/
def Network.Valid {n r : ℕ} (N : Network n r) : Prop :=
  N.indegree N.root = 0 ∧ N.outdegree N.root = 2 ∧
  (∀ v, Relation.ReflTransGen N.arc N.root v ∧ ¬ Relation.TransGen N.arc v v) ∧
  (∀ i, N.indegree (N.leaf i) = 1 ∧ N.outdegree (N.leaf i) = 0) ∧
  (∀ i, N.indegree (N.retic i) = 2 ∧ N.outdegree (N.retic i) = 1 ∧
    N.parent i false ≠ N.parent i true ∧
    ∀ b, N.arc (N.parent i b) (N.retic i)) ∧
  (∀ v, v ≠ N.root → (∀ i, N.leaf i ≠ v) → (∀ i, N.retic i ≠ v) →
    N.indegree v = 1 ∧ N.outdegree v = 2) ∧
  (∀ v, N.outdegree v > 0 → ∃ u, N.arc v u ∧ N.indegree u = 1) ∧
  (∀ i, ¬ N.arc N.root (N.retic i))

def Network.switchArcs {n r : ℕ} (N : Network n r) (s : Choice r) :
    Finset (Vertex n r × Vertex n r) :=
  N.arcs.filter fun uv => ∀ i : Fin r, uv.2 = N.retic i → uv.1 = N.parent i (s i)

def Network.Isomorphic {n r t : ℕ} (N : Network n r) (M : Network n t) : Prop :=
  ∃ e : Vertex n r ≃ Vertex n t,
    (∀ i, e (N.leaf i) = M.leaf i) ∧
    (∀ u v, N.arc u v ↔ M.arc (e u) (e v))

def Admissible (q : ℕ) (μ p : ℝ) : Prop :=
  0 < μ ∧ μ < 1/(q : ℝ) ∧ 0 < p ∧ p < 1 ∧ p ≠ 1/2

noncomputable def transition {r : ℕ} (p : ℝ) (a b : Choice r) : ℝ :=
  ∏ i : Fin r, if a i = b i then 1-p else p

noncomputable def mutation {q : ℕ} (μ : ℝ) (a b : Fin q) : ℝ :=
  if a = b then 1 - ((q-1 : ℕ) : ℝ)*μ else μ

noncomputable def emission {n r q : ℕ} (N : Network n r) (μ : ℝ)
    (s : Choice r) (column : Pattern n q) : ℝ :=
  (1/(q : ℝ)) *
    ∑ assign : Vertex n r → Fin q,
      if ∀ x, assign (N.leaf x) = column x then
        ∏ uv ∈ N.switchArcs s, mutation μ (assign uv.1) (assign uv.2)
      else 0

noncomputable def suffixLaw {n r q : ℕ} (N : Network n r) (μ p : ℝ) :
    List (Pattern n q) → Choice r → ℝ
  | [], _ => 1
  | column :: word, previous =>
    ∑ next : Choice r,
      transition p previous next * emission N μ next column * suffixLaw N μ p word next

noncomputable def wordLaw {n r q : ℕ} (N : Network n r) (μ p : ℝ) :
    List (Pattern n q) → ℝ
  | [] => 1
  | column :: word =>
      (∑ s : Choice r, emission N μ s column * suffixLaw N μ p word s) / (2^r : ℝ)

def blockLength (n : ℕ) : ℕ :=
  let K := 2^(n-1)
  (2*K+1)*((K-1)^2+1)+1

abbrev Word (n q k : ℕ) := Fin k → Pattern n q
abbrev Candidate (n : ℕ) := Σ r : Fin n, Network n r.val

def Exhaustive {n : ℕ} (candidates : List (Candidate n)) : Prop :=
  (∀ M ∈ candidates, M.2.Valid) ∧
  ∀ (r : ℕ) (N : Network n r), N.Valid → ∃ M ∈ candidates, N.Isomorphic M.2

noncomputable def empirical {n q : ℕ} (s k : ℕ)
    (data word : List (Pattern n q)) : ℝ :=
  (((List.range s).filter fun i => decide (((data.drop i).take k) = word)).length : ℝ) / s

noncomputable def maxError {n q : ℕ} (M : Candidate n) (μ p : ℝ) (s : ℕ)
    (data : List (Pattern n q)) : ℝ := by
  classical
  exact (Finset.univ : Finset (Word n q (blockLength n))).toList.foldl
    (fun b w =>
      max b |empirical s (blockLength n) data (List.ofFn w) - wordLaw M.2 μ p (List.ofFn w)|) 0

def InStage (q j : ℕ) (μ p : ℝ) : Prop :=
  1/(j : ℝ) ≤ μ ∧ μ ≤ 1/(q : ℝ) - 1/(j : ℝ) ∧
  1/(j : ℝ) ≤ p ∧ p ≤ 1 - 1/(j : ℝ) ∧ 1/(j : ℝ) ≤ |p - 1/2|

noncomputable def stageFits {n q : ℕ} (j s : ℕ) (data : List (Pattern n q))
    (M : Candidate n) : Prop :=
  ∃ (u v : Fin (s+1)),
    let μ : ℝ := (u.val : ℝ)/s
    let p : ℝ := (v.val : ℝ)/s
    InStage q j μ p ∧ (maxError M μ p s data)^4 ≤ 1/(s : ℝ)

def stageSchedule {n : ℕ} (s : ℕ) (candidates : List (Candidate n)) : List (ℕ × Candidate n) :=
  (List.range s).flatMap fun j => candidates.map fun M => (j+1,M)

noncomputable def estimate {n q : ℕ} (candidates : List (Candidate n))
    (fallback : Candidate n) (s : ℕ) (data : List (Pattern n q)) : Candidate n := by
  classical
  let ordered := stageSchedule s candidates
  exact ((ordered.find? fun e => decide (stageFits e.1 s data e.2)).map Prod.snd).getD fallback

noncomputable def successMass {n r q : ℕ} (N : Network n r) (μ p : ℝ)
    (candidates : List (Candidate n)) (fallback : Candidate n) (s : ℕ) : ℝ := by
  classical
  exact ∑ w : Word n q (s + blockLength n - 1),
    if N.Isomorphic (estimate candidates fallback s (List.ofFn w)).2 then
      wordLaw N μ p (List.ofFn w)
    else 0

end RMNetwork

open RMNetwork
namespace RMNetworkChallenge

/-- Theorem 1. Identification by the law of one block of the specified length. -/
theorem blockIdentifies {n r t q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (M : Network n t) (hN : N.Valid) (hM : M.Valid)
    (μ p μ' p' : ℝ) (params : Admissible q μ p) (params' : Admissible q μ' p')
    (block : ∀ w : Word n q (blockLength n),
       wordLaw N μ p (List.ofFn w) = wordLaw M μ' p' (List.ofFn w)) :
    N.Isomorphic M ∧ r = t ∧ μ = μ' ∧ (0 < r → p = p') := by
  sorry

/-- Theorem 2. Pointwise consistency of the rational finite-grid estimator. -/
theorem gridConsistent {n r q : ℕ} (taxa : 2 ≤ n) (alphabet : 2 ≤ q)
    (N : Network n r) (hN : N.Valid) (μ p : ℝ) (params : Admissible q μ p)
    (candidates : List (Candidate n)) (complete : Exhaustive candidates)
    (fallback : Candidate n) :
    Filter.Tendsto (successMass N μ p candidates fallback) Filter.atTop (nhds 1) := by
  sorry

/-- The valid candidate family is exhaustively enumerable. -/
theorem finiteCandidates (n : ℕ) (taxa : 2 ≤ n) :
    ∃ candidates : List (Candidate n), Exhaustive candidates := by
  sorry

/-- Counting stage-grid-topology evaluations. Each model probability evaluation
has fixed arithmetic dimension at fixed n and q, as in Theorem 2. -/
theorem evaluationBound {n : ℕ} (candidates : List (Candidate n)) (s : ℕ) :
    (stageSchedule s candidates).length *
        (s+1)^2 ≤ s * (s+1)^2 * candidates.length := by
  sorry

end RMNetworkChallenge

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


namespace RMNetworkChallenge

open Filter MeasureTheory ProbabilityTheory RMLogDet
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

end RMNetworkChallenge
