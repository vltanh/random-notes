module

public import Mathlib

/-! Binary trees have numbered leaf labels and win-side bits at each fork.
A shortest sequence changes the tree at every step. Each requested subtree is encoded
by its nonempty leaf subset in the reference. -/

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover

abbrev Pick := ℕ × ℕ
abbrev Position := List Bool
abbrev Orientation := Position → Bool

inductive Tree where
  | tip (label : ℕ)
  | fork (left right : Tree)
  deriving DecidableEq

def Tree.labels : Tree → List ℕ
  | .tip x => [x]
  | .fork a b => a.labels ++ b.labels

def Tree.leaves (T : Tree) : Finset ℕ := T.labels.toFinset

def Tree.restrict : Tree → Finset ℕ → Option Tree
  | .tip x, A => if x ∈ A then some (.tip x) else none
  | .fork a b, A =>
      match a.restrict A, b.restrict A with
      | some U, some V => some (.fork U V)
      | some U, none => some U
      | none, some V => some V
      | none, none => none

def Tree.pick : Tree → Pick → Tree
  | .tip z, _ => .tip z
  | .fork (.tip x) (.tip y), (a, b) =>
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then .tip b
      else .fork (.tip x) (.tip y)
  | .fork U V, p => .fork (U.pick p) (V.pick p)

def Tree.reduce (T : Tree) (S : List Pick) : Tree := S.foldl Tree.pick T

def Effective : Tree → List Pick → Prop
  | _, [] => True
  | T, p :: tail => T.pick p ≠ T ∧ Effective (T.pick p) tail

def Minimal (T : Tree) (S : List Pick) : Prop :=
  Effective T S ∧ ∃ x, T.reduce S = .tip x

def Target (T : Tree) (A : Finset ℕ) : Prop := A.Nonempty ∧ A ⊆ T.leaves

def Covers (T : Tree) (S : List Pick) (A : Finset ℕ) (survival : Bool) : Prop :=
  ∃ U x, T.restrict A = some U ∧ U.reduce S = .tip x ∧
    (survival = true → T.reduce S = .tip x)

def Coverable (T : Tree) (F : Finset (Finset ℕ)) (k : ℕ) : Prop :=
  ∃ C : List (List Pick), C.length ≤ k ∧ (∀ S ∈ C, Minimal T S) ∧
    ∀ A ∈ F, ∃ S ∈ C, Covers T S A false

def Tree.profileFrom : Tree → Position → Finset ℕ → Bool → List (Position × Bool)
  | .tip _, _, _, _ => []
  | .fork a b, p, A, survival =>
      if a.leaves ∩ A = ∅ then
        (if survival then [(p, true)] else []) ++ b.profileFrom (p ++ [true]) A survival
      else if b.leaves ∩ A = ∅ then
        (if survival then [(p, false)] else []) ++ a.profileFrom (p ++ [false]) A survival
      else a.profileFrom (p ++ [false]) A true ++ b.profileFrom (p ++ [true]) A true

def Tree.profile (T : Tree) (A : Finset ℕ) (survival : Bool) : List (Position × Bool) :=
  T.profileFrom [] A survival

def Extends (o : Orientation) (req : List (Position × Bool)) : Prop :=
  ∀ q ∈ req, o q.1 = q.2

def Tree.canonicalFrom : Tree → Position → Orientation → List Pick × ℕ
  | .tip x, _, _ => ([], x)
  | .fork a b, p, o =>
      let (s, x) := a.canonicalFrom (p ++ [false]) o
      let (t, y) := b.canonicalFrom (p ++ [true]) o
      if o p then (s ++ t ++ [(x, y)], y) else (s ++ t ++ [(y, x)], x)

def Tree.canonical (T : Tree) (o : Orientation) : List Pick :=
  (T.canonicalFrom [] o).1

def Conflict (T : Tree) (A B : Finset ℕ) : Prop :=
  ∃ p s, (p, s) ∈ T.profile A false ∧ (p, !s) ∈ T.profile B false

def Coloring {α : Type} (V : Finset α) (adj : α → α → Prop) (k : ℕ) : Prop :=
  ∃ c : α → ℕ, (∀ v ∈ V, c v < k) ∧
    ∀ v ∈ V, ∀ w ∈ V, adj v w → c v ≠ c w

def Bucket (T : Tree) (F : Finset (Finset ℕ)) (p : Position) (s : Bool) :
    Finset (Finset ℕ) := F.filter fun A => (p, s) ∈ T.profile A false

def SparseConflict (T : Tree) (choose : Position → Bool → Finset ℕ)
    (A B : Finset ℕ) : Prop :=
  ∃ p s, (p, s) ∈ T.profile A false ∧ (p, !s) ∈ T.profile B false ∧
    (A = choose p s ∨ B = choose p (!s))

def ValidGraph (V : Finset ℕ) (E : List (ℕ × ℕ)) : Prop :=
  E.Nodup ∧ ∀ edge ∈ E, edge.1 ∈ V ∧ edge.2 ∈ V ∧ edge.1 < edge.2

def GraphAdj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

def edgeLabels (low high : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Finset ℕ
  | [], _, _ => ∅
  | (u, v) :: es, i, vertex =>
      let tail := edgeLabels low high es (i + 1) vertex
      if vertex = u then insert (low i) tail
      else if vertex = v then insert (high i) tail
      else tail

def combFrom : List (ℕ × ℕ) → ℕ → Tree
  | [], _ => .tip 0
  | _ :: es, i => .fork (.fork (.tip (2*i + 1)) (.tip (2*i + 2))) (combFrom es (i + 1))

def combTree (E : List (ℕ × ℕ)) : Tree := combFrom E 0

def combTarget (E : List (ℕ × ℕ)) (v : ℕ) : Finset ℕ :=
  insert 0 (edgeLabels (fun i => 2*i + 1) (fun i => 2*i + 2) E 0 v)

def perfectFrom : ℕ → ℕ → Tree
  | 0, i =>
      .fork (.fork (.tip (4*i)) (.tip (4*i + 1)))
        (.fork (.tip (4*i + 2)) (.tip (4*i + 3)))
  | h + 1, i => .fork (perfectFrom h i) (perfectFrom h (i + 2^h))

def perfectTarget (h : ℕ) (E : List (ℕ × ℕ)) (v : ℕ) : Finset ℕ :=
  ((Finset.range (2^h)).image fun i => 4*i) ∪
    edgeLabels (fun i => 4*i + 2) (fun i => 4*i + 3) E 0 v

end ExplicitCover

namespace ExplicitCoverChallenge

open ExplicitCover

theorem canonical_profile (T : Tree) (ht : T.labels.Nodup) (o : Orientation) :
    Minimal T (T.canonical o) ∧
    ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T (T.canonical o) A survival ↔ Extends o (T.profile A survival) := by
  sorry

theorem minimal_profile (T : Tree) (ht : T.labels.Nodup) (S : List Pick)
    (hs : Minimal T S) :
    ∃ o : Orientation, ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T S A survival ↔ Extends o (T.profile A survival) := by
  sorry

theorem coverable_iff_colorable (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (k : ℕ) :
    Coverable T F k ↔ Coloring F (Conflict T) k := by
  sorry

theorem two_coloring_sparsification (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A)
    (choose : Position → Bool → Finset ℕ)
    (hchoose : ∀ p s, (Bucket T F p s).Nonempty → choose p s ∈ Bucket T F p s) :
    Coloring F (SparseConflict T choose) 2 ↔ Coloring F (Conflict T) 2 := by
  sorry

theorem comb_target_size (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (v : ℕ) (hv : v ∈ V) :
    Target (combTree E) (combTarget E v) ∧ 0 ∈ combTarget E v ∧
    (combTarget E v).card = 1 + (E.filter fun e => e.1 == v || e.2 == v).length := by
  sorry

theorem comb_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (k : ℕ) :
    (∀ u ∈ V, ∀ v ∈ V, Conflict (combTree E) (combTarget E u) (combTarget E v) ↔
      GraphAdj E u v) ∧
    (Coverable (combTree E) (V.image (combTarget E)) k ↔ Coloring V (GraphAdj E) k) := by
  sorry

theorem perfect_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (h k : ℕ) (hp : E.length ≤ 2^h) :
    (∀ u ∈ V, ∀ v ∈ V,
      Conflict (perfectFrom h 0) (perfectTarget h E u) (perfectTarget h E v) ↔
        GraphAdj E u v) ∧
    (Coverable (perfectFrom h 0) (V.image (perfectTarget h E)) k ↔
      Coloring V (GraphAdj E) k) := by
  sorry

end ExplicitCoverChallenge
