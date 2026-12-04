module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
A minimal sequence changes the network at every step. A subnetwork is encoded
by a partial switching and pruning to a nonempty leaf set. -/

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets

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

def Shape.weight : Shape → ℕ
  | .tip _ => 1
  | .fork _ a b => max (a.weight * b.weight) (a.weight + b.weight)
  | .triangle _ _ _ a h => a.weight * h.weight + h.weight
  | .shortcut _ _ _ _ a b h =>
      h.weight + max (a.weight * b.weight * h.weight) (b.weight * h.weight + a.weight)
  | .diamond _ _ _ _ a b h =>
      h.weight + max (a.weight * b.weight * h.weight) (a.weight + b.weight)

def Network.PartialSwitching (N : Network) (A : Finset Arc) : Prop :=
  A ⊆ N.arcs ∧
    (∀ e ∈ N.arcs, e.2 ∉ N.reticulations → e ∈ A) ∧
    (∀ h ∈ N.reticulations, 1 ≤ (A.filter fun e => e.2 = h).card)

noncomputable def Network.prune (N : Network) (A : Finset Arc) (Y : Finset ℕ) : Network := by
  classical
  let B := A.filter fun e => ∃ y ∈ Y, Relation.ReflTransGen (arcRel A) e.2 y
  exact Network.suppress N.nodes.card ⟨N.root, B⟩

def IsoOnLeaves (N M : Network) : Prop :=
  ∃ f : ℕ → ℕ, f N.root = M.root ∧
    (∀ x ∈ N.nodes, ∀ y ∈ N.nodes, f x = f y → x = y) ∧
    (∀ x ∈ N.leaves, f x = x) ∧
    N.nodes.image f = M.nodes ∧
    (N.arcs.image fun e => (f e.1, f e.2)) = M.arcs

def Subnetwork (N M : Network) : Prop :=
  M.Binary ∧ M.leaves.Nonempty ∧ M.leaves ⊆ N.leaves ∧
    ∃ A : Finset Arc, N.PartialSwitching A ∧
      IsoOnLeaves (N.prune A M.leaves) M

def Reduced (N M : Network) (S : List Pair) (survival : Bool) : Prop :=
  (M.reduce S).arcs = ∅ ∧ (survival = true → (N.reduce S).root = (M.reduce S).root)

def Cover (N : Network) (F : Finset (List Pair)) (survival tc : Bool) : Prop :=
  (∀ S ∈ F, MinimalReduction N S ∧ (tc = true → TreeChildSequence S)) ∧
    ∀ M : Network, Subnetwork N M → ∃ S ∈ F, Reduced N M S survival

def FiniteCover (N : Network) (tc : Bool) : Prop :=
  ∃ F : Finset (List Pair), Cover N F false tc

def Optimal (N : Network) (survival tc : Bool) (k : ℕ) : Prop :=
  (∃ F : Finset (List Pair), Cover N F survival tc ∧ F.card = k) ∧
    ∀ F : Finset (List Pair), Cover N F survival tc → k ≤ F.card

def ShortArms (N : Network) : Prop :=
  ∀ r h : ℕ, h ∈ N.reticulations →
    ((cycleArcs N).filter fun e => e.1 = r).card = 2 →
    ∀ path : List ℕ, path.head? = some r → path.getLast? = some h →
      path.Nodup → path.IsChain (arcRel (cycleArcs N)) → path.length ≤ 3

def RootTriangleOnly (N : Network) : Prop :=
  ∃ a h : ℕ, N.reticulations = {h} ∧
    (N.root, a) ∈ N.arcs ∧ (N.root, h) ∈ N.arcs ∧ (a, h) ∈ N.arcs

def Shape.OnlyTriangles : Shape → Prop
  | .tip _ => True
  | .fork _ a b | .triangle _ _ _ a b => a.OnlyTriangles ∧ b.OnlyTriangles
  | .shortcut _ _ _ _ _ _ _ | .diamond _ _ _ _ _ _ _ => False

def Shape.ValueDomain (P : Shape) : Prop :=
  P.OnlyTriangles ∨
    match P with
    | .diamond _ _ _ _ a b h => a.OnlyTriangles ∧ b.OnlyTriangles ∧ h.OnlyTriangles
    | _ => False

def GridValue (x y z : ℕ) : ℕ :=
  x*y*z + z*max x y + (if z = 1 then min x y else if x = 1 ∧ y = 1 then 1 else 0)

def Shape.subnetworkValue (P : Shape) : ℕ :=
  match P with
  | .diamond _ _ _ _ a b h => GridValue a.weight b.weight h.weight
  | _ => (P.ports.map Shape.weight).prod

end ReticulateTargets

namespace ReticulateTargetsChallenge

open ReticulateTargets

theorem level_one_targets_tree_child (N M : Network) (hN : LevelOne N) (hM : Subnetwork N M) :
    LevelOne M ∧ M.TreeChild ∧ ∃ S : List Pair, MinimalReduction M S ∧ TreeChildSequence S := by
  sorry

theorem nonterminal_obstruction (N : Network) (hN : LevelOne N) (hwide : ¬ShortArms N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧ M.reticulations.card = 1 ∧
      ∀ S : List Pair, MinimalReduction N S → ¬Reduced N M S false := by
  sorry

theorem short_arm_common_survivor (N M : Network) (hN : LevelOne N)
    (hshort : ShortArms N) (hM : Subnetwork N M) :
    ∃ S : List Pair, MinimalReduction N S ∧ Reduced N M S true := by
  sorry

theorem finite_orchard_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N false ↔ ShortArms N := by
  sorry

theorem finite_tcs_subnetwork_cover (N : Network) (hN : LevelOne N) :
    FiniteCover N true ↔ N.reticulations = ∅ ∨ RootTriangleOnly N := by
  sorry

theorem tcs_subnetwork_obstruction (N : Network) (hN : LevelOne N)
    (hretic : N.reticulations ≠ ∅) (hbad : ¬RootTriangleOnly N) :
    ∃ M : Network, Subnetwork N M ∧ M.leaves.card = 2 ∧
      ∀ S : List Pair, MinimalReduction N S → TreeChildSequence S → ¬Reduced N M S false := by
  sorry

theorem equal_finite_subnetwork_optima (N : Network) (hN : LevelOne N)
    (hgood : N.reticulations = ∅ ∨ RootTriangleOnly N) :
    ∃ k : ℕ, Optimal N false false k ∧ Optimal N false true k := by
  sorry

theorem survival_fork_triangle (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.OnlyTriangles) : Optimal P.graph true false P.weight := by
  sorry

theorem exact_subnetwork_cover_value (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.ValueDomain) : Optimal P.graph false false P.subnetworkValue := by
  sorry

end ReticulateTargetsChallenge
