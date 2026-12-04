import Mathlib

namespace WeightedOrchardMu

open scoped BigOperators

structure Graph where
  vertices : Finset ℕ
  arcs : Finset (ℕ × ℕ)
  taxa : Finset ℕ

def successors (g : Graph) (v : ℕ) : Finset ℕ :=
  g.vertices.filter (fun w => (v, w) ∈ g.arcs)

def parents (g : Graph) (v : ℕ) : Finset ℕ :=
  g.vertices.filter (fun w => (w, v) ∈ g.arcs)

def indegree (g : Graph) (v : ℕ) : ℕ := (parents g v).card
def outdegree (g : Graph) (v : ℕ) : ℕ := (successors g v).card

def paths (g : Graph) : ℕ → ℕ → ℕ → ℕ
  | 0, v, w => if v = w then 1 else 0
  | fuel + 1, v, w =>
      (if v = w then 1 else 0) +
      ∑ u ∈ successors g v, paths g fuel u w

def pathMultiplicity (g : Graph) (v w : ℕ) : ℕ :=
  paths g g.vertices.card v w

def reticulations (g : Graph) : Finset ℕ :=
  g.vertices.filter (fun v => 2 ≤ indegree g v)

def R (g : Graph) (v : ℕ) : ℕ :=
  ∑ r ∈ reticulations g, pathMultiplicity g v r

def W (g : Graph) (v : ℕ) : ℕ :=
  ∑ r ∈ reticulations g, (indegree g r - 1) * pathMultiplicity g v r

structure Row where
  leafCounts : List ℕ
  reticulationCount : ℕ
  weightedCount : ℕ
  rootChild : Bool

def row (g : Graph) (v : ℕ) : Row :=
  ⟨(g.taxa.sort (· ≤ ·)).map (pathMultiplicity g v),
   R g v, W g v, decide (0 < ((parents g v).filter (fun u => indegree g u = 0)).card)⟩

def encoding (g : Graph) : Multiset Row := g.vertices.val.map (row g)

def valid (g : Graph) : Prop :=
  (∀ e ∈ g.arcs, e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices) ∧
  (∀ v ∈ g.vertices, pathMultiplicity g v v = 1) ∧
  g.taxa ⊆ g.vertices ∧
  (∃ root ∈ g.vertices, indegree g root = 0 ∧
    ((g.vertices = {root} ∧ g.taxa = {root} ∧ g.arcs = ∅) ∨
     (root ∉ g.taxa ∧ 2 ≤ outdegree g root ∧
      ∀ v ∈ g.vertices, v ≠ root →
        (v ∈ g.taxa ∧ indegree g v = 1 ∧ outdegree g v = 0) ∨
        (v ∉ g.taxa ∧ indegree g v = 1 ∧ outdegree g v = 2) ∨
        (v ∉ g.taxa ∧ 2 ≤ indegree g v ∧ outdegree g v = 1))))

def eraseVertex (g : Graph) (v : ℕ) : Graph :=
  ⟨g.vertices.erase v, g.arcs.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v), g.taxa.erase v⟩

def suppress (g : Graph) (v : ℕ) : Graph :=
  if outdegree g v = 1 ∧ indegree g v ≤ 1 then
    let after := eraseVertex g v
    { after with arcs := after.arcs ∪ ((parents g v).product (successors g v)) }
  else g

def legalReduction (g : Graph) (pair : ℕ × ℕ) (h : Graph) : Prop :=
  let b := pair.1
  let a := pair.2
  a ∈ g.taxa ∧ b ∈ g.taxa ∧ a ≠ b ∧
  ∃ p q, parents g a = {p} ∧ parents g b = {q} ∧
    ((p = q ∧ h = suppress (eraseVertex g b) p) ∨
     (p ≠ q ∧ indegree g p ≤ 1 ∧ 2 ≤ indegree g q ∧ (p, q) ∈ g.arcs ∧
      h = suppress (suppress {g with arcs := g.arcs.erase (p, q)} p) q))

inductive Complete : Graph → List (ℕ × ℕ) → Prop where
  | single {g : Graph} (h : ∃ a, g.vertices = {a} ∧ g.taxa = {a} ∧ g.arcs = ∅) :
      Complete g []
  | step {g h : Graph} {p : ℕ × ℕ} {ps : List (ℕ × ℕ)}
      (move : legalReduction g p h) (finish : Complete h ps) : Complete g (p :: ps)

def Orchard (g : Graph) : Prop := ∃ ps, Complete g ps

def LabelIso (g h : Graph) : Prop :=
  ∃ f : {v // v ∈ g.vertices} ≃ {v // v ∈ h.vertices},
    (∀ i, i.val ∈ g.taxa → (f i).val = i.val) ∧
    ∀ u v, (u.val, v.val) ∈ g.arcs ↔ ((f u).val, (f v).val) ∈ h.arcs

end WeightedOrchardMu
