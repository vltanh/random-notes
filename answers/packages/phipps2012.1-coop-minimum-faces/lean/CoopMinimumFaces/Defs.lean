import Mathlib

namespace CoopMinimumFaces

structure WeightedEdge where
  left : ℕ
  right : ℕ
  weight : ℚ
  deriving DecidableEq

structure PlaneMap where
  vertices : Finset ℕ
  edges : List WeightedEdge
  rotation : ℕ → List ℕ
  terminals : List ℕ

def dartSet (g : PlaneMap) : Finset ℕ :=
  Finset.range (2 * g.edges.length)

def twin (a : ℕ) : ℕ :=
  if a % 2 = 0 then a + 1 else a - 1

def edgeAt (g : PlaneMap) (a : ℕ) : WeightedEdge :=
  g.edges[a / 2]?.getD ⟨0, 0, 0⟩

def source (g : PlaneMap) (a : ℕ) : ℕ :=
  if a % 2 = 0 then (edgeAt g a).left else (edgeAt g a).right

def faceNext (g : PlaneMap) (a : ℕ) : ℕ :=
  let cyclic := g.rotation (source g (twin a))
  cyclic[(cyclic.idxOf (twin a) + 1) % cyclic.length]?.getD (twin a)

def faceOrbit (g : PlaneMap) (a : ℕ) : List ℕ :=
  a :: (((List.range (2 * g.edges.length)).map fun k => ((faceNext g)^[k + 1]) a)
    |>.takeWhile (fun d => d != a))

def faceRep (g : PlaneMap) (a : ℕ) : ℕ :=
  (faceOrbit g a).foldl min a

def allFaces (g : PlaneMap) : Finset ℕ :=
  (dartSet g).image (faceRep g)

def follows (g : PlaneMap) : ℕ → List ℕ → ℕ → Prop
  | u, [], v => u = v
  | u, a :: rest, v =>
      a ∈ dartSet g ∧ source g a = u ∧ follows g (source g (twin a)) rest v

def pathCost (g : PlaneMap) (path : List ℕ) : ℚ :=
  (path.map fun d => (edgeAt g d).weight).sum

def exactDistance (g : PlaneMap) (u v : ℕ) (cost : ℚ) : Prop :=
  (∃ path, follows g u path v ∧ pathCost g path = cost) ∧
  ∀ path, follows g u path v → cost ≤ pathCost g path

def nonnegative (g : PlaneMap) : Prop :=
  ∀ e ∈ g.edges, 0 ≤ e.weight

def validRotation (g : PlaneMap) : Prop :=
  (∀ e ∈ g.edges, e.left ∈ g.vertices ∧ e.right ∈ g.vertices) ∧
  (∀ v ∈ g.vertices, (g.rotation v).Nodup ∧
    ∀ a, a ∈ g.rotation v ↔ a ∈ dartSet g ∧ source g a = v)

def connected (g : PlaneMap) : Prop :=
  ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, ∃ path, follows g u path v

def diskEmbedded (g : PlaneMap) : Prop :=
  validRotation g ∧ connected g ∧ nonnegative g ∧
  g.vertices.card + (allFaces g).card = g.edges.length + 2 ∧
  g.terminals.Nodup ∧ (∀ t ∈ g.terminals, t ∈ g.vertices) ∧
  ∃ outer ∈ dartSet g, g.terminals.Sublist ((faceOrbit g outer).map (source g))

def isCOOP (g : PlaneMap) : Prop :=
  diskEmbedded g ∧ g.terminals.length ≥ 3 ∧
  ∀ v ∈ g.vertices, (g.rotation v).length = 1 ↔ v ∈ g.terminals

def simple (g : PlaneMap) : Prop :=
  (∀ e ∈ g.edges, e.left ≠ e.right) ∧
  (g.edges.map fun e => (min e.left e.right, max e.left e.right)).Nodup

def normalized (g : PlaneMap) : Prop :=
  isCOOP g ∧ simple g ∧
  ∀ v ∈ g.vertices, v ∉ g.terminals → 3 ≤ (g.rotation v).length

def rank (g : PlaneMap) : ℕ :=
  g.edges.length + 1 - g.vertices.card

def taxon (g : PlaneMap) (i : ℕ) : ℕ :=
  g.terminals[i]?.getD 0

def MetricTable := ℕ → ℕ → ℚ

def realizes (g : PlaneMap) (d : MetricTable) : Prop :=
  ∀ i < g.terminals.length, ∀ j < g.terminals.length,
    exactDistance g (taxon g i) (taxon g j) (d i j)

def satisfiesPotential (g : PlaneMap) (d : MetricTable) (p : ℕ → ℕ → ℚ) : Prop :=
  (∀ i < g.terminals.length, p i (taxon g i) = 0) ∧
  (∀ i < g.terminals.length, ∀ j < g.terminals.length, p i (taxon g j) = d i j) ∧
  (∀ i < g.terminals.length, ∀ e ∈ g.edges, |p i e.left - p i e.right| ≤ e.weight) ∧
  ∀ i < g.terminals.length, ∀ j < g.terminals.length,
    ∃ path, follows g (taxon g i) path (taxon g j) ∧ pathCost g path = d i j

def gapInterval (g : PlaneMap) (i j : ℕ) : Finset ℕ :=
  ((g.terminals.drop i).take (j - i)).toFinset

def cutCost (g : PlaneMap) (u : Finset ℕ) : ℚ :=
  ((g.edges.filter fun e =>
    decide ((e.left ∈ u ∧ e.right ∉ u) ∨ (e.left ∉ u ∧ e.right ∈ u))).map
      WeightedEdge.weight).sum

def feasibleSide (g : PlaneMap) (gaps u : Finset ℕ) : Prop :=
  u ⊆ g.vertices ∧ u ∩ g.terminals.toFinset = gaps

def cheapestSide (g : PlaneMap) (gaps u : Finset ℕ) : Prop :=
  feasibleSide g gaps u ∧ ∀ v, feasibleSide g gaps v → cutCost g u ≤ cutCost g v

def minimalCheapest (g : PlaneMap) (gaps u : Finset ℕ) : Prop :=
  cheapestSide g gaps u ∧ ∀ v, cheapestSide g gaps v → u ⊆ v

def cutRealizes (g : PlaneMap) (d : MetricTable) : Prop :=
  ∀ i < g.terminals.length, ∀ j < g.terminals.length, i < j →
    ∃ u, cheapestSide g (gapInterval g i j) u ∧ cutCost g u = d i j

def wellFormedTable (n : ℕ) (d : MetricTable) : Prop :=
  (∀ i < n, d i i = 0) ∧
  (∀ i < n, ∀ j < n, d i j = d j i) ∧
  (∀ i < n, ∀ j < n, 0 ≤ d i j) ∧
  ∀ i < n, ∀ j < n, ∀ k < n, d i k ≤ d i j + d j k

def hiddenCount (g : PlaneMap) : ℕ :=
  g.vertices.card - g.terminals.length

end CoopMinimumFaces
