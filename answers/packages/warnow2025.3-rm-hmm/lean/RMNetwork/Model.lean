module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS
