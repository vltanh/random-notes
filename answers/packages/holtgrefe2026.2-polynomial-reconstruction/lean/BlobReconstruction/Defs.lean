import Mathlib

namespace BlobReconstruction

/-- Whether the endpoints of an edge are unordered or are tail and head. -/
inductive Edge where
  | undirected (a b : ℕ)
  | arc (tail head : ℕ)
  deriving DecidableEq

/-- Canonical endpoint order for an undirected edge. -/
def link (a b : ℕ) : Edge := .undirected (min a b) (max a b)

/-- Subdivide one edge by `w` and attach the new leaf `x` to `w`.
    Only the segment entering the old reticulation remains directed. -/
def insertedEdges (edges : Finset Edge) (atEdge : Edge) (w x : ℕ) : Finset Edge :=
  let rest := edges.erase atEdge
  match atEdge with
  | .undirected a b => insert (link w x) (insert (link a w) (insert (link w b) rest))
  | .arc a b => insert (link w x) (insert (link a w) (insert (.arc w b) rest))

/-- The orientation-aware suppression in the insertion proof. -/
def suppressInsertion (edges : Finset Edge) (atEdge : Edge) (w x : ℕ) :
    Finset Edge :=
  let rest := edges.erase (link w x)
  match atEdge with
  | .undirected a b => insert atEdge ((rest.erase (link a w)).erase (link w b))
  | .arc a b => insert atEdge ((rest.erase (link a w)).erase (.arc w b))

/-- The query bound for a piece before multiplying by the cost of simulation. -/
def insertionBudget (d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range d, (2 * m + 6)

def pieceBudget (q d : ℕ) : ℕ :=
  (if q = 4 then (d - 1).choose 2 else d.choose 3) + insertionBudget d + 1

/-- Maximum number of trees under a bounded alphabet of oracle answers. -/
def transcriptCapacity (outcomes calls : ℕ) : ℕ := outcomes ^ calls

end BlobReconstruction
