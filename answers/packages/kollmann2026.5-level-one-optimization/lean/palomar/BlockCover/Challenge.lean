module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
A minimal sequence changes the network at every step. A displayed tree is encoded
by the hierarchy of its labelled leaf clusters after restriction to its leaf set. -/

set_option autoImplicit false

@[expose] public section

namespace BlockCover

abbrev Arc := ℕ × ℕ
abbrev Pair := ℕ × ℕ

structure Network where
  root : ℕ
  arcs : Finset Arc
  deriving DecidableEq

def Network.nodes (N : Network) : Finset ℕ :=
  insert N.root ((N.arcs.image Prod.fst) ∪ (N.arcs.image Prod.snd))

def Network.parents (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.2 = v).image Prod.fst

def Network.children (N : Network) (v : ℕ) : Finset ℕ :=
  (N.arcs.filter fun e => e.1 = v).image Prod.snd

def Network.inDegree (N : Network) (v : ℕ) : ℕ := (N.parents v).card

def Network.outDegree (N : Network) (v : ℕ) : ℕ := (N.children v).card

def Network.leaves (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.outDegree v = 0

def Network.reticulations (N : Network) : Finset ℕ :=
  N.nodes.filter fun v => N.inDegree v = 2

def arcRel (A : Finset Arc) (u v : ℕ) : Prop := (u, v) ∈ A

def Network.Binary (N : Network) : Prop :=
  N.inDegree N.root = 0 ∧
  (N.outDegree N.root = 2 ∨ N.nodes = {N.root}) ∧
  (∀ v, ¬ Relation.TransGen (arcRel N.arcs) v v) ∧
  (∀ v ∈ N.nodes, v ≠ N.root →
    (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 2 ∧ N.outDegree v = 1))

def Network.TreeChild (N : Network) : Prop :=
  N.Binary ∧
    ∀ v ∈ N.nodes, N.outDegree v ≠ 0 →
      ∃ w ∈ N.children v, N.inDegree w = 1

def Network.Normal (N : Network) : Prop :=
  N.TreeChild ∧
    ∀ e ∈ N.arcs, ¬ Relation.TransGen (arcRel (N.arcs.erase e)) e.1 e.2

def Network.Tree (T : Network) : Prop := T.Binary ∧ T.reticulations = ∅

def Network.Switching (N : Network) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧
    (∀ e ∈ N.arcs, N.inDegree e.2 ≠ 2 → e ∈ A) ∧
    (∀ v ∈ N.reticulations, (A.filter fun e => e.2 = v).card = 1)

noncomputable def Network.hierarchy (N : Network) (A : Finset Arc) (Y : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact (N.nodes.image fun u =>
    Y.filter (Relation.ReflTransGen (arcRel A) u)).erase ∅

def Network.Displays (N T : Network) : Prop :=
  T.Tree ∧ T.leaves ⊆ N.leaves ∧
    ∃ A, N.Switching A ∧
      N.hierarchy A T.leaves = T.hierarchy T.arcs T.leaves

noncomputable def Network.suppress : ℕ → Network → Network
  | 0, N => N
  | k + 1, N =>
    match (N.children N.root).toList with
    | [v] => Network.suppress k ⟨v, N.arcs.erase (N.root, v)⟩
    | _ =>
      match (N.nodes.filter fun v => N.inDegree v = 1 ∧ N.outDegree v = 1).toList with
      | [] => N
      | v :: _ =>
        let u := (N.parents v).toList.headD N.root
        let w := (N.children v).toList.headD N.root
        Network.suppress k ⟨N.root, insert (u, w) ((N.arcs.erase (u, v)).erase (v, w))⟩

noncomputable def Network.pick (N : Network) (p : Pair) : Network :=
  let (x, y) := p
  if x = y ∨ x ∉ N.leaves ∨ y ∉ N.leaves then N else
    match (N.parents x).toList, (N.parents y).toList with
    | [u], [v] =>
      if u = v then
        Network.suppress N.nodes.card ⟨N.root, N.arcs.erase (u, x)⟩
      else if N.inDegree u = 2 ∧ (v, u) ∈ N.arcs then
        Network.suppress N.nodes.card ⟨N.root, N.arcs.erase (v, u)⟩
      else N
    | _, _ => N

noncomputable def Network.reduce (N : Network) (S : List Pair) : Network :=
  S.foldl Network.pick N

def sequenceCondition : List Pair → Prop
  | [] => True
  | p :: tail =>
    ((tail.getLast?.map Prod.snd).getD p.2 = p.2 ∨ ∃ q ∈ tail, q.1 = p.2) ∧
      sequenceCondition tail

def CPS (X : Finset ℕ) (S : List Pair) : Prop :=
  (∀ p ∈ S, p.1 ≠ p.2 ∧ p.1 ∈ X ∧ p.2 ∈ X) ∧ sequenceCondition S

def Effective : Network → List Pair → Prop
  | _, [] => True
  | N, p :: tail => N.pick p ≠ N ∧ Effective (N.pick p) tail

def CommonReduction (N T : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ (N.reduce S).arcs = ∅ ∧ (T.reduce S).arcs = ∅

def CommonMinimal (N T : Network) : Prop :=
  ∃ S, CommonReduction N T S ∧ Effective N S

def undirected (A : Finset Arc) (u v : ℕ) : Prop :=
  (u,v) ∈ A ∨ (v,u) ∈ A

def Bridge (N : Network) (e : Arc) : Prop :=
  e ∈ N.arcs ∧ ¬Relation.TransGen (undirected (N.arcs.erase e)) e.1 e.2

noncomputable def cycleArcs (N : Network) : Finset Arc := by
  classical
  exact N.arcs.filter fun e => ¬Bridge N e

def LevelOne (N : Network) : Prop :=
  N.Binary ∧
    ∀ x ∈ N.reticulations, ∀ y ∈ N.reticulations, x ≠ y →
      ¬Relation.TransGen (undirected (cycleArcs N)) x y

def TreeChildSequence : List Pair → Prop
  | [] => True
  | p :: tail => (∀ q ∈ tail, q.2 ≠ p.1) ∧ TreeChildSequence tail

def MinimalReduction (N : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ Effective N S ∧ (N.reduce S).arcs = ∅

def ReducedFor (N T : Network) (S : List Pair) (survival : Bool) : Prop :=
  (T.reduce S).arcs = ∅ ∧
  (survival = true → (N.reduce S).root = (T.reduce S).root)

def Cover (N : Network) (C : Finset (List Pair)) (survival tc : Bool) : Prop :=
  (∀ S ∈ C, MinimalReduction N S ∧ (tc = true → TreeChildSequence S)) ∧
  ∀ T : Network, N.Displays T → ∃ S ∈ C, ReducedFor N T S survival

def Optimal (N : Network) (survival tc : Bool) (k : ℕ) : Prop :=
  (∃ C : Finset (List Pair), Cover N C survival tc ∧ C.card = k) ∧
  ∀ C : Finset (List Pair), Cover N C survival tc → k ≤ C.card

def IncompatibleFamily (N : Network) (F : Finset Network) : Prop :=
  (∀ T ∈ F, N.Displays T) ∧
  ∀ S : List Pair, MinimalReduction N S →
    ∀ T ∈ F, ∀ U ∈ F, ReducedFor N T S true → ReducedFor N U S true → T = U

inductive Shape where
  | tip (x : ℕ)
  | fork (root : ℕ) (a b : Shape)
  | triangle (root side hybrid : ℕ) (a h : Shape)
  | shortcut (root outer inner hybrid : ℕ) (a b h : Shape)
  | diamond (root left right hybrid : ℕ) (a b h : Shape)

def Shape.root : Shape → ℕ
  | .tip v | .fork v _ _ | .triangle v _ _ _ _ |
      .shortcut v _ _ _ _ _ _ | .diamond v _ _ _ _ _ _ => v

def Shape.vertices : Shape → List ℕ
  | .tip x => [x]
  | .fork r a b => [r] ++ a.vertices ++ b.vertices
  | .triangle r s v a h => [r, s, v] ++ a.vertices ++ h.vertices
  | .shortcut r s t v a b h | .diamond r s t v a b h =>
      [r, s, t, v] ++ a.vertices ++ b.vertices ++ h.vertices

def Shape.edges : Shape → Finset Arc
  | .tip _ => ∅
  | .fork r a b => {(r, a.root), (r, b.root)} ∪ a.edges ∪ b.edges
  | .triangle r s v a h =>
      {(r, v), (r, s), (s, v), (s, a.root), (v, h.root)} ∪ a.edges ∪ h.edges
  | .shortcut r s t v a b h =>
      {(r, v), (r, s), (s, t), (t, v), (s, a.root), (t, b.root), (v, h.root)} ∪
        a.edges ∪ b.edges ∪ h.edges
  | .diamond r s t v a b h =>
      {(r, s), (r, t), (s, v), (t, v), (s, a.root), (t, b.root), (v, h.root)} ∪
        a.edges ∪ b.edges ∪ h.edges

def Shape.graph (P : Shape) : Network := ⟨P.root, P.edges⟩

def Shape.ports : Shape → List Shape
  | .tip _ => []
  | .fork _ a b | .triangle _ _ _ a b => [a, b]
  | .shortcut _ _ _ _ a b h | .diamond _ _ _ _ a b h => [a, b, h]

def Shape.contract (P : Shape) (representative : Shape → ℕ) : Shape :=
  match P with
  | .tip x => .tip x
  | .fork r a b => .fork r (.tip (representative a)) (.tip (representative b))
  | .triangle r s v a h =>
      .triangle r s v (.tip (representative a)) (.tip (representative h))
  | .shortcut r s t v a b h =>
      .shortcut r s t v (.tip (representative a)) (.tip (representative b))
        (.tip (representative h))
  | .diamond r s t v a b h =>
      .diamond r s t v (.tip (representative a)) (.tip (representative b))
        (.tip (representative h))

def Shape.weight : Shape → ℕ
  | .tip _ => 1
  | .fork _ a b => max (a.weight * b.weight) (a.weight + b.weight)
  | .triangle _ _ _ a h => a.weight * h.weight + h.weight
  | .shortcut _ _ _ _ a b h =>
      h.weight + max (a.weight * b.weight * h.weight) (b.weight * h.weight + a.weight)
  | .diamond _ _ _ _ a b h =>
      h.weight + max (a.weight * b.weight * h.weight) (a.weight + b.weight)

def Shape.Admissible : Shape → Bool → Prop
  | .tip _, _ => True
  | .fork _ a b, _ | .triangle _ _ _ a b, _ =>
      a.Admissible false ∧ b.Admissible false
  | .shortcut _ _ _ _ a b h, _ =>
      a.Admissible false ∧ b.Admissible false ∧ h.Admissible false
  | .diamond _ _ _ _ a b h, atRoot =>
      a.Admissible false ∧ b.Admissible false ∧ h.Admissible false ∧
        (atRoot = true ∨ a.weight * b.weight * h.weight ≤ a.weight + b.weight)

def Shape.ordinary (P : Shape) : ℕ := (P.ports.map Shape.weight).prod

def Shape.internalProjection (P : Shape) (S : List Pair) : List Pair :=
  S.filter fun p => decide (p.1 ∈ P.graph.leaves ∧ p.2 ∈ P.graph.leaves)

def Shape.blockProjection (P : Shape) (S : List Pair) : List Pair :=
  S.filter fun p =>
    !(P.ports.any fun Q => decide (p.1 ∈ Q.graph.leaves ∧ p.2 ∈ Q.graph.leaves))

noncomputable def Shape.representative (S : List Pair) (P : Shape) : ℕ :=
  (P.graph.reduce (P.internalProjection S)).root

def ShortRootGall (N : Network) : Prop :=
  ∃ h : ℕ, N.reticulations = {h} ∧
    (((N.root, h) ∈ N.arcs ∧
      ((∃ a : ℕ, (N.root, a) ∈ N.arcs ∧ (a, h) ∈ N.arcs) ∨
       (∃ a b : ℕ, (N.root, a) ∈ N.arcs ∧ (a, b) ∈ N.arcs ∧ (b, h) ∈ N.arcs))) ∨
     (∃ a b : ℕ, a ≠ b ∧ (N.root, a) ∈ N.arcs ∧ (N.root, b) ∈ N.arcs ∧
       (a, h) ∈ N.arcs ∧ (b, h) ∈ N.arcs))

end BlockCover

namespace BlockCoverChallenge

open BlockCover

theorem factor_at_ports (P : Shape) (hids : P.vertices.Nodup)
    (hp : P.ports ≠ []) (S : List Pair) (hs : MinimalReduction P.graph S)
    (T : Network) (ht : P.graph.Displays T) :
    (∀ Q ∈ P.ports, MinimalReduction Q.graph (Q.internalProjection S)) ∧
    MinimalReduction (P.contract (Shape.representative S)).graph (P.blockProjection S) ∧
    (T.reduce ((P.ports.flatMap fun Q => Q.internalProjection S) ++
      P.blockProjection S)).leaves = (T.reduce S).leaves := by
  sorry

theorem exact_survival_short_blocks (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible true) : Optimal P.graph true false P.weight := by
  sorry

theorem incompatible_short_block_family (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible false) :
    ∃ F : Finset Network, IncompatibleFamily P.graph F ∧ F.card = P.weight := by
  sorry

theorem exact_orchard_short_blocks (P : Shape) (hids : P.vertices.Nodup)
    (hgood : P.Admissible true) : Optimal P.graph false false P.ordinary := by
  sorry

theorem binary_level_one_finite_tcs (N : Network) (hlevel : LevelOne N) :
    (∃ C : Finset (List Pair), Cover N C false true) ↔
      N.reticulations = ∅ ∨ ShortRootGall N := by
  sorry

theorem binary_level_one_tcs_obstruction (N : Network) (hlevel : LevelOne N)
    (hretic : N.reticulations ≠ ∅) (hbad : ¬ ShortRootGall N) :
    ∃ T : Network, N.Displays T ∧ (T.leaves.card = 2 ∨ T.leaves.card = 3) ∧
      ∀ S : List Pair, MinimalReduction N S → TreeChildSequence S →
        ¬ReducedFor N T S false := by
  sorry

theorem binary_level_one_equal_finite_optima (N : Network) (hlevel : LevelOne N)
    (hgood : N.reticulations = ∅ ∨ ShortRootGall N) :
    ∃ k : ℕ, Optimal N false false k ∧ Optimal N false true k := by
  sorry

end BlockCoverChallenge
