module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
A minimal sequence changes the network at every step. A displayed tree is encoded
by the hierarchy of its labelled leaf clusters after restriction to its leaf set. -/

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover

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

def LongShortcut (N : Network) : Prop :=
  ∃ (e : Arc) (path : List ℕ), e ∈ N.arcs ∧
    path.head? = some e.1 ∧ path.getLast? = some e.2 ∧ 5 ≤ path.length ∧
    path.Nodup ∧ path.IsChain (arcRel (N.arcs.erase e))

def MinimalReduction (N : Network) (S : List Pair) : Prop :=
  CPS N.leaves S ∧ Effective N S ∧ (N.reduce S).arcs = ∅

def FiniteCover (N : Network) : Prop :=
  ∃ cover : Finset (List Pair),
    (∀ S ∈ cover, MinimalReduction N S) ∧
    ∀ T : Network, N.Displays T → ∃ S ∈ cover, (T.reduce S).arcs = ∅

def TripleCover (N : Network) : Prop :=
  ∀ T : Network, N.Displays T → T.leaves.card = 3 → CommonMinimal N T

def CommonSurvives (N T : Network) : Prop :=
  ∃ S : List Pair, MinimalReduction N S ∧ (T.reduce S).arcs = ∅ ∧
    (N.reduce S).root = (T.reduce S).root

end LevelOneCover

namespace LevelOneCoverChallenge

open LevelOneCover

theorem tree_common_survivor (N T : Network) (htree : N.Tree) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  sorry

theorem level_one_orchard (N : Network) (hlevel : LevelOne N) :
    ∃ S, MinimalReduction N S := by
  sorry

theorem long_shortcut_obstructs_triple (N : Network) (hlevel : LevelOne N)
    (hbad : LongShortcut N) :
    ∃ T : Network, N.Displays T ∧ T.leaves.card = 3 ∧ ¬CommonMinimal N T := by
  sorry

theorem short_galls_common_survivor (N T : Network) (hlevel : LevelOne N)
    (hgood : ¬LongShortcut N) (hdisplay : N.Displays T) :
    CommonSurvives N T := by
  sorry

theorem level_one_finite_cover (N : Network) (hlevel : LevelOne N) :
    (FiniteCover N ↔ ¬LongShortcut N) ∧ (TripleCover N ↔ FiniteCover N) := by
  sorry

end LevelOneCoverChallenge
