import Mathlib

namespace OrchardMu

open scoped BigOperators

structure Graph where
  vertices : Finset ℕ
  arcs : Finset (ℕ × ℕ)

def successors (g : Graph) (v : ℕ) : Finset ℕ :=
  g.vertices.filter (fun w => (v, w) ∈ g.arcs)

def parents (g : Graph) (v : ℕ) : Finset ℕ :=
  g.vertices.filter (fun w => (w, v) ∈ g.arcs)

def indegree (g : Graph) (v : ℕ) : ℕ := (parents g v).card
def outdegree (g : Graph) (v : ℕ) : ℕ := (successors g v).card

def pathCount (g : Graph) : ℕ → ℕ → ℕ → ℕ
  | 0, v, w => if v = w then 1 else 0
  | fuel + 1, v, w =>
      (if v = w then 1 else 0) +
        ∑ u ∈ successors g v, pathCount g fuel u w

def taxon (i : Fin 7) : ℕ := 18 + i.val
def taxa : Finset ℕ := Finset.univ.image taxon

def mu (g : Graph) (v : ℕ) (i : Fin 7) : ℕ :=
  pathCount g g.vertices.card v (taxon i)

def semiBinaryStackFree (g : Graph) : Prop :=
  (∀ a ∈ g.arcs, a.1 ∈ g.vertices ∧ a.2 ∈ g.vertices) ∧
  (∀ v ∈ g.vertices, pathCount g g.vertices.card v v = 1) ∧
  taxa ⊆ g.vertices ∧
  (∃ r ∈ g.vertices, r ∉ taxa ∧ indegree g r = 0 ∧ outdegree g r = 2 ∧
    ∀ v ∈ g.vertices, v ≠ r → (
      (v ∈ taxa ∧ indegree g v = 1 ∧ outdegree g v = 0) ∨
      (v ∉ taxa ∧ indegree g v = 1 ∧ outdegree g v = 2) ∨
      (v ∉ taxa ∧ 2 ≤ indegree g v ∧ outdegree g v = 1 ∧
        ∀ w ∈ successors g v, indegree g w = 1)))

def eraseVertex (g : Graph) (v : ℕ) : Graph :=
  ⟨g.vertices.erase v, g.arcs.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)⟩

def suppress (g : Graph) (v : ℕ) : Graph :=
  if outdegree g v = 1 ∧ indegree g v ≤ 1 then
    let g' := eraseVertex g v
    ⟨g'.vertices, g'.arcs ∪ ((parents g v).product (successors g v))⟩
  else g

def legalReduction (g : Graph) (pair : ℕ × ℕ) (g' : Graph) : Prop :=
  let a := pair.1
  let b := pair.2
  a ∈ taxa ∧ b ∈ taxa ∧ a ∈ g.vertices ∧ b ∈ g.vertices ∧ a ≠ b ∧
  outdegree g a = 0 ∧ outdegree g b = 0 ∧
  ∃ p q, parents g a = {p} ∧ parents g b = {q} ∧
    ((p = q ∧ g' = suppress (eraseVertex g a) p) ∨
     (p ≠ q ∧ 2 ≤ indegree g p ∧ indegree g q ≤ 1 ∧
        (q, p) ∈ g.arcs ∧ successors g p = {a} ∧
        successors g q = {p, b} ∧
        g' = suppress (suppress ⟨g.vertices, g.arcs.erase (q, p)⟩ q) p))

inductive Complete : Graph → List (ℕ × ℕ) → Prop where
  | single {g : Graph} (h : ∃ a ∈ taxa, g.vertices = {a} ∧ g.arcs = ∅) : Complete g []
  | step {g h : Graph} {q : ℕ × ℕ} {qs : List (ℕ × ℕ)}
      (move : legalReduction g q h) (follow : Complete h qs) : Complete g (q :: qs)

-- Vertex numbering follows the topological order listed in the package.
def commonArcs : Finset (ℕ × ℕ) := {
  (0, 1), (0, 2), (1, 5), (1, 3), (2, 8), (2, 4), (3, 6), (3, 7),
  (4, 9), (4, 10), (6, 21), (6, 15), (7, 22), (7, 17),
  (8, 11), (8, 12), (9, 23), (9, 11), (10, 24), (10, 12),
  (11, 13), (12, 14), (13, 15), (13, 16), (14, 16), (14, 17),
  (15, 18), (16, 19), (17, 20)
}

def left : Graph := ⟨Finset.range 25, commonArcs ∪ {(5, 11), (5, 17)}⟩
def right : Graph := ⟨Finset.range 25, commonArcs ∪ {(5, 15), (5, 12)}⟩

def leftCertificate : List (ℕ × ℕ) :=
  [(18, 21), (20, 22), (19, 18), (20, 19), (18, 20), (19, 24), (18, 19),
   (22, 21), (20, 21), (18, 23), (24, 23), (19, 23), (21, 23)]

def rightCertificate : List (ℕ × ℕ) :=
  [(20, 22), (18, 21), (19, 20), (18, 19), (20, 18), (19, 23), (20, 19),
   (21, 22), (18, 22), (20, 24), (23, 24), (19, 24), (22, 24)]

def labelIsomorphism (g h : Graph) : Prop :=
  ∃ f : Equiv.Perm (Fin 25),
    (∀ i : Fin 25, i.val ∈ taxa → f i = i) ∧
    ∀ i j : Fin 25, (i.val, j.val) ∈ g.arcs ↔ ((f i).val, (f j).val) ∈ h.arcs

end OrchardMu
