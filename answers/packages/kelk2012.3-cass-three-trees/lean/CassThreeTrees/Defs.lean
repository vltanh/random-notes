import Mathlib

namespace CassThreeTrees

abbrev Cluster := Finset ℕ
abbrev Family := Finset Cluster
abbrev Arc := ℕ × ℕ

def taxa : Cluster := {1, 2, 3, 4, 5, 6, 7, 8}

def atoms : Family := taxa.image fun x => {x}

def firstTree : Family := {{1, 2}, {1, 2, 3, 4}, {3, 4}, {5, 6, 7, 8}, {5, 8}, {6, 7}}

def secondTree : Family := {{1, 2, 3, 4, 5}, {1, 3}, {1, 3, 4}, {1, 3, 4, 5}, {6, 7}, {6, 7, 8}}

def thirdTree : Family := {{1, 5, 6, 7}, {1, 5, 6, 7, 8}, {2, 3, 4}, {3, 4}, {5, 6}, {5, 6, 7}}

def wanted : Family := firstTree ∪ secondTree ∪ thirdTree

def compatible (a b : Cluster) : Prop := Disjoint a b ∨ a ⊆ b ∨ b ⊆ a

def laminar (f : Family) : Prop := ∀ a ∈ f, ∀ b ∈ f, compatible a b

def separating (f : Family) (ground : Cluster) : Prop :=
  ∀ a : Cluster, a ⊂ ground → 2 ≤ a.card → ∃ b ∈ f, ¬compatible a b

def restrict (f : Family) (ground : Cluster) : Family :=
  (f.image fun c => c ∩ ground).erase ∅

def unionAtoms (blocks : Family) : Cluster :=
  blocks.biUnion id

def isST (f : Family) (blocks : Family) (s : Cluster) : Prop :=
  s.Nonempty ∧ (∃ chosen ⊆ blocks, unionAtoms chosen = s) ∧
  (∀ c ∈ f, compatible s c) ∧ laminar (restrict f s)

noncomputable def maximalST (f : Family) (blocks : Family) : Family := by
  classical
  exact (unionAtoms blocks).powerset.filter fun s =>
    isST f blocks s ∧ ∀ t, isST f blocks t → s ⊆ t → s = t

noncomputable def project (f : Family) (blocks : Family) : Family := by
  classical
  exact f.filter fun c => ∀ s ∈ blocks, ¬ c ⊂ s

structure Graph where
  vertices : Finset ℕ
  edges : Finset Arc
  leaf : ℕ → Option Cluster

def incoming (n : Graph) (v : ℕ) : Finset Arc :=
  n.edges.filter fun e => e.2 = v

def outgoing (n : Graph) (v : ℕ) : Finset Arc :=
  n.edges.filter fun e => e.1 = v

def reach (e : Finset Arc) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun u v => (u, v) ∈ e

def roots (n : Graph) : Finset ℕ :=
  n.vertices.filter fun v => incoming n v = ∅

def rooted (n : Graph) : Prop :=
  (∀ e ∈ n.edges, e.1 ∈ n.vertices ∧ e.2 ∈ n.vertices) ∧
  (∃ root, roots n = {root} ∧ ∀ v ∈ n.vertices, reach n.edges root v) ∧
  (∀ e ∈ n.edges, ¬reach n.edges e.2 e.1)

def labelled (n : Graph) (blocks : Family) : Prop :=
  (∀ s ∈ blocks, ∃! v, v ∈ n.vertices ∧ outgoing n v = ∅ ∧ n.leaf v = some s) ∧
  (∀ v ∈ n.vertices,
    (outgoing n v = ∅ → ∃ s ∈ blocks, n.leaf v = some s) ∧
    (outgoing n v ≠ ∅ → n.leaf v = none)) ∧
  ∀ v ∉ n.vertices, n.leaf v = none

def switching (n : Graph) (kept : Finset Arc) : Prop :=
  kept ⊆ n.edges ∧
  ∀ v ∈ n.vertices, (kept.filter fun e => e.2 = v).card = if incoming n v = ∅ then 0 else 1

noncomputable def descendants (n : Graph) (switch : Finset Arc) (v : ℕ) : Cluster := by
  classical
  exact (n.vertices.filter fun w => reach switch v w).biUnion
    fun w => (n.leaf w).getD ∅

def represents (n : Graph) (f : Family) : Prop :=
  ∀ c ∈ f, ∃ kept e, switching n kept ∧ e ∈ kept ∧ descendants n kept e.2 = c

def exactTree (n : Graph) (f blocks : Family) (stem : Bool) : Prop :=
  rooted n ∧ labelled n blocks ∧
  (∀ v ∈ n.vertices, (incoming n v).card ≤ 1) ∧
  (∀ v ∈ n.vertices, (outgoing n v).card = 1 → stem = true ∧ v ∈ roots n) ∧
  (stem = true → ∀ r ∈ roots n, (outgoing n r).card = 1) ∧
  ∀ c ⊂ unionAtoms blocks, c.Nonempty → c ∉ blocks → (represents n {c} ↔ c ∈ f)

def internalArcs (n : Graph) (v : Finset ℕ) : Finset Arc :=
  n.edges.filter fun e => e.1 ∈ v ∧ e.2 ∈ v

def undirectedReach (e : Finset Arc) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun u v => (u, v) ∈ e ∨ (v, u) ∈ e

def connected (n : Graph) (v : Finset ℕ) : Prop :=
  ∀ a ∈ v, ∀ b ∈ v, undirectedReach (internalArcs n v) a b

def biconnected (n : Graph) (v : Finset ℕ) : Prop :=
  v.Nonempty ∧ connected n v ∧ ∀ x ∈ v, connected n (v.erase x)

def atMostLevel (n : Graph) (k : ℕ) : Prop :=
  ∀ v ⊆ n.vertices, biconnected n v → (internalArcs n v).card + 1 ≤ v.card + k

def phylogenetic (n : Graph) : Prop :=
  rooted n ∧ labelled n atoms ∧
  ∀ v ∈ n.vertices,
    ((outgoing n v).card = 1 → 2 ≤ (incoming n v).card) ∧
    (outgoing n v = ∅ → (incoming n v).card = 1)

def connectedIncompatibility (f : Family) : Prop :=
  ∀ a ∈ f, ∀ b ∈ f,
    Relation.ReflTransGen (fun c d => c ∈ f ∧ d ∈ f ∧ ¬compatible c d) a b

noncomputable def deleteStep (f blocks : Family) (x : Cluster) : Family × Family :=
  let kept := blocks.erase x
  let before := restrict f (unionAtoms kept)
  if x = ∅ then (before, kept)
  else let groups := maximalST before kept
       (project before groups, groups)

noncomputable def dropNode (n : Graph) (v : ℕ) : Graph := by
  classical
  exact ⟨n.vertices.erase v, n.edges.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v),
    fun u => if u = v then none else n.leaf u⟩

def graft (n local : Graph) (formerLeaf localRoot : ℕ) (embed : ℕ → ℕ) (out : Graph) : Prop :=
  Function.Injective embed ∧ embed localRoot = formerLeaf ∧
  (∀ u ∈ local.vertices, u ≠ localRoot → embed u ∉ n.vertices) ∧
  out.vertices = n.vertices ∪ local.vertices.image embed ∧
  out.edges = n.edges ∪ local.edges.image (fun e => (embed e.1, embed e.2)) ∧
  (∀ v ∈ n.vertices, v ≠ formerLeaf → out.leaf v = n.leaf v) ∧
  (∀ v ∈ local.vertices, out.leaf (embed v) = local.leaf v) ∧
  ∀ v ∉ out.vertices, out.leaf v = none

/-- Expand every new atom by a strict tree of its original atom rows. -/
inductive Inflate (before old : Family) : Family → Graph → Graph → Prop
  | done {n} : Inflate before old ∅ n n
  | next {pending n mid out cluster local leaf root embed}
      (member : cluster ∈ pending) (named : leaf ∈ n.vertices ∧ n.leaf leaf = some cluster)
      (tree : exactTree local (restrict before cluster) (old.filter (fun x => x ⊆ cluster)) false)
      (localRoot : root ∈ roots local) (merge : graft n local leaf root embed mid)
      (rest : Inflate before old (pending.erase cluster) mid out) :
      Inflate before old pending n out

def hang (n : Graph) (first second : Arc) (x : Cluster) : Graph :=
  let a := n.vertices.sup id + 1
  let b := a + 1
  let r := b + 1
  let leaf := r + 1
  let joins := if first = second then {(first.1, a), (a, b), (b, first.2)}
    else {(first.1, a), (a, first.2), (second.1, b), (b, second.2)}
  ⟨n.vertices ∪ {a, b, r, leaf},
    (n.edges.erase first |>.erase second) ∪ joins ∪ {(a, r), (b, r), (r, leaf)},
    fun v => if v = leaf then some x else if v ∈ n.vertices then n.leaf v else none⟩

inductive RawCass : ℕ → Family → Family → Graph → Prop
  | base {f blocks n} (tree : exactTree n f blocks true) : RawCass 0 f blocks n
  | grow {k f blocks x reduced expanded a b}
      (choice : x = ∅ ∨ x ∈ blocks)
      (recursed : RawCass k (deleteStep f blocks x).1 (deleteStep f blocks x).2 reduced)
      (expansion : Inflate (restrict f (unionAtoms (blocks.erase x))) (blocks.erase x)
        ((deleteStep f blocks x).2 \ (blocks.erase x)) reduced expanded)
      (edge₁ : a ∈ expanded.edges) (edge₂ : b ∈ expanded.edges)
      (covers : represents (hang expanded a b x) f) :
      RawCass (k + 1) f blocks (hang expanded a b x)

def reduceArc (n : Graph) (u v : ℕ) : Graph :=
  ⟨n.vertices.erase u,
    (n.edges.erase (u, v)).image (fun e =>
      (if e.1 = u then v else e.1, if e.2 = u then v else e.2)),
    fun w => if w = u then none else n.leaf w⟩

inductive TidyStep : Graph → Graph → Prop
  | bareLeaf {n v} (member : v ∈ n.vertices)
      (endVertex : outgoing n v = ∅) (empty : n.leaf v = none ∨ n.leaf v = some ∅) :
      TidyStep n (dropNode n v)
  | unary {n u v} (only : outgoing n u = {(u, v)})
      (one : (incoming n u).card ≤ 1) (unlabelled : n.leaf u = none) :
      TidyStep n (reduceArc n u v)
  | adjacentRetics {n u v} (only : outgoing n u = {(u, v)})
      (both : 2 ≤ (incoming n u).card ∧ 2 ≤ (incoming n v).card) (unlabelled : n.leaf u = none) :
      TidyStep n (reduceArc n u v)

def figureNetwork : Graph :=
  let edges : Finset Arc := {
    (0, 9), (0, 10), (9, 11), (9, 12), (10, 13), (10, 14), (11, 8), (11, 18),
    (13, 2), (13, 19), (12, 7), (12, 15), (15, 6), (15, 16), (14, 4), (14, 17),
    (17, 3), (17, 16), (16, 20), (20, 18), (20, 19), (18, 5), (19, 1)}
  ⟨Finset.range 21, edges, fun v => if v ∈ taxa then some {v} else none⟩

end CassThreeTrees
