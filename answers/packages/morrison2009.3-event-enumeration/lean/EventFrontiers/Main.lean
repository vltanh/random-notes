import Mathlib

/-! Draft definitions and targets for morrison2009.3. -/

open Finset
open scoped BigOperators

namespace EventFrontiers

structure Obligation (E : Type) where
  candidates : Finset E
  exact : Bool

structure Rule (E : Type) where
  left : E
  right : E
  forbidLeft : Bool
  forbidRight : Bool

structure Problem (E : Type) where
  allowed : Finset E
  weight : E → ℚ
  obligations : List (Obligation E)
  rules : List (Rule E)
  arcs : E → E → Prop

variable {E : Type} [DecidableEq E]

def onSelection (p : Problem E) (picked : Finset E) (a b : E) : Prop :=
  a ∈ picked ∧ b ∈ picked ∧ p.arcs a b

def respects (picked : Finset E) (r : Rule E) : Prop :=
  ¬ (decide (r.left ∈ picked) = r.forbidLeft ∧
      decide (r.right ∈ picked) = r.forbidRight)

def covers (picked : Finset E) (o : Obligation E) : Prop :=
  if o.exact then (picked ∩ o.candidates).card = 1 else
    (picked ∩ o.candidates).Nonempty

def feasible (p : Problem E) (picked : Finset E) : Prop :=
  picked ⊆ p.allowed ∧ (∀ o ∈ p.obligations, covers picked o) ∧
    (∀ r ∈ p.rules, respects picked r) ∧
    ∀ i, ¬ Relation.TransGen (onSelection p picked) i i

def cost (p : Problem E) (picked : Finset E) : ℚ := ∑ i ∈ picked, p.weight i

noncomputable def optimal (p : Problem E) : Finset (Finset E) := by
  classical
  exact p.allowed.powerset.filter fun x =>
    feasible p x ∧ ∀ y, feasible p y → cost p x ≤ cost p y

structure CutSummary (E : Type) where
  selectedLive : Finset E
  hits : Finset ℕ
  reach : E → E → Prop

noncomputable def liveAt (p : Problem E) (prefix : Finset E) : Finset E := by
  classical
  exact prefix.filter fun a =>
    ∃ b ∈ p.allowed \ prefix, p.arcs a b ∨ p.arcs b a ∨
      ∃ rule ∈ p.rules, (rule.left = a ∧ rule.right = b) ∨
                         (rule.left = b ∧ rule.right = a)

def finished (p : Problem E) (prefix : Finset E) (o : Obligation E) : Prop :=
  o.candidates ∩ p.allowed ⊆ prefix

noncomputable def prefixValid (p : Problem E) (prefix picked : Finset E) : Prop :=
  picked ⊆ p.allowed ∩ prefix ∧
    (∀ o ∈ p.obligations, finished p prefix o → covers picked o) ∧
    (∀ o ∈ p.obligations, o.exact = true → (picked ∩ o.candidates).card ≤ 1) ∧
    (∀ r ∈ p.rules, r.left ∈ prefix → r.right ∈ prefix → respects picked r) ∧
    ∀ i, ¬ Relation.TransGen (onSelection p picked) i i

noncomputable def signature (p : Problem E) (prefix picked : Finset E) : CutSummary E := by
  classical
  let live := liveAt p prefix
  exact ⟨picked ∩ live,
    (range p.obligations.length).filter (fun j =>
      ∃ o, p.obligations[j]? = some o ∧ ¬ finished p prefix o ∧
        (picked ∩ o.candidates).Nonempty),
    fun a b => a ∈ live ∧ b ∈ live ∧ Relation.TransGen (onSelection p picked) a b⟩

theorem equivalent_suffixes {p : Problem E} {prefix x y : Finset E}
    (hclosed : ∀ r ∈ p.rules, r.left ∈ p.allowed ∧ r.right ∈ p.allowed)
    (hx : prefixValid p prefix x) (hy : prefixValid p prefix y)
    (hsame : signature p prefix x = signature p prefix y)
    {suffix : Finset E} (hdisjoint : Disjoint prefix suffix) :
    feasible p (x ∪ suffix) ↔ feasible p (y ∪ suffix) := by
  sorry

noncomputable def suffixOptima (p : Problem E) (prefix picked : Finset E) :
    Finset (Finset E) := by
  classical
  exact (p.allowed \ prefix).powerset.filter fun x => feasible p (picked ∪ x) ∧
    ∀ y ⊆ p.allowed \ prefix, feasible p (picked ∪ y) → cost p x ≤ cost p y

theorem suffix_optima_by_signature {p : Problem E} {prefix x y : Finset E}
    (hclosed : ∀ r ∈ p.rules, r.left ∈ p.allowed ∧ r.right ∈ p.allowed)
    (hx : prefixValid p prefix x) (hy : prefixValid p prefix y)
    (hsame : signature p prefix x = signature p prefix y) :
    suffixOptima p prefix x = suffixOptima p prefix y := by
  sorry

noncomputable def branch {n : ℕ} (p : Problem (Fin n))
    (i : Fin n) (picked : Finset (Fin n)) (yes : Bool) :
    Finset (Finset (Fin n)) :=
  (optimal p).filter fun x =>
    (∀ j, j < i → (j ∈ x ↔ j ∈ picked)) ∧ decide (i ∈ x) = yes

noncomputable def branchCount {n : ℕ} (p : Problem (Fin n)) (i : Fin n)
    (picked : Finset (Fin n)) (yes : Bool) : ℕ := (branch p i picked yes).card

noncomputable def rankTrace {n : ℕ} (p : Problem (Fin n)) (rank : ℕ) : Finset (Fin n) :=
  ((List.finRange n).foldl (fun (cursor, picked) i =>
    let left := branchCount p i picked false
    if cursor < left then (cursor, picked) else (cursor-left, insert i picked))
    (rank, ∅)).2

theorem rank_bijection {n : ℕ} (p : Problem (Fin n)) :
    Set.BijOn (rankTrace p) (Set.Iio (optimal p).card) (↑(optimal p)) := by
  sorry

inductive Tile (V : Type) (m : ℕ) where
  | state : V → Fin m → Bool → Tile V m
  | edge : V → V → Fin m → Fin m → Bool → Bool → Tile V m
  deriving DecidableEq, Fintype

abbrev Occupancy (V : Type) (m : ℕ) := V → Fin m → Bool

structure Affine (V : Type) (m : ℕ) where
  branches : Finset (V × V)
  fixed : V → Fin m → Option Bool
  opening : V → V → Bool → ℚ
  extension : V → V → Bool → ℚ

noncomputable def matchesFixed {V : Type} {m : ℕ} (a : Affine V m)
    (x : Occupancy V m) : Prop :=
  ∀ v c b, a.fixed v c = some b → x v c = b

def beforeColumn {m : ℕ} (c : Fin m) : Fin m :=
  ⟨c.val - 1, by omega⟩

def affineCost {V : Type} {m : ℕ} (a : Affine V m) (x : Occupancy V m) : ℚ :=
  ∑ e ∈ a.branches, ∑ c : Fin m,
    let p := e.1
    let q := e.2
    let b := x p c
    if b = x q c then 0 else
      if c.val > 0 ∧ x p (beforeColumn c) = b ∧ x q (beforeColumn c) = x q c
      then a.extension p q b else a.opening p q b

noncomputable def maximalTile {V : Type} {m : ℕ} (x : Occupancy V m)
    (u v : V) (l r : Fin m) (a b : Bool) : Prop :=
  l ≤ r ∧ (∀ j, l ≤ j → j ≤ r → x u j = a ∧ x v j = b) ∧
  if a = b then l = r else
    (∀ j : Fin m, j.val+1 = l.val → ¬ (x u j = a ∧ x v j = b)) ∧
    (∀ j : Fin m, r.val+1 = j.val → ¬ (x u j = a ∧ x v j = b))

noncomputable def emitted {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (a : Affine V m) (x : Occupancy V m) : Finset (Tile V m) := by
  classical
  exact univ.filter fun t => match t with
    | .state v c bit => x v c = bit
    | .edge u v l r alpha beta => (u,v) ∈ a.branches ∧ maximalTile x u v l r alpha beta

noncomputable def templates {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (a : Affine V m) : Finset (Tile V m) := by
  classical
  exact univ.filter fun t => match t with
    | .state v c bit => a.fixed v c = none ∨ a.fixed v c = some bit
    | .edge u v l r alpha beta => (u,v) ∈ a.branches ∧ l ≤ r ∧ (alpha = beta → l = r) ∧
        ∀ c : Fin m, l ≤ c → c ≤ r →
          (a.fixed u c = none ∨ a.fixed u c = some alpha) ∧
          (a.fixed v c = none ∨ a.fixed v c = some beta)

noncomputable def compileAffine {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (a : Affine V m) : Problem (Tile V m) := by
  classical
  let available := templates a
  let states := (univ : Finset (V × Fin m)).toList.map fun (v,c) =>
    ⟨available.filter (fun t => t = .state v c false ∨ t = .state v c true), true⟩
  let edgeColumns := (a.branches ×ˢ (univ : Finset (Fin m))).toList
  let covered := edgeColumns.map fun ((u,v),c) =>
    ⟨available.filter (fun t => match t with
      | .edge p q l r _ _ => p = u ∧ q = v ∧ l ≤ c ∧ c ≤ r
      | .state _ _ _ => False), true⟩
  let rules := (available ×ˢ available).toList.filterMap
    (fun (t,w) => match t,w with
    | .edge u v l r alpha beta, .state p j k =>
        if (p = u ∧ k = alpha ∨ p = v ∧ k = beta) ∧ l ≤ j ∧ j ≤ r
        then some ⟨t,w,true,false⟩ else none
    | .edge u v _ r alpha beta, .edge p q l _ x y =>
        if u = p ∧ v = q ∧ alpha ≠ beta ∧ alpha = x ∧ beta = y ∧ r.val+1 = l.val
        then some ⟨t,w,true,true⟩ else none
    | _,_ => none)
  exact ⟨available, fun t => match t with
    | .state _ _ _ => 0
    | .edge u v l r alpha beta =>
        if alpha = beta then 0 else a.opening u v alpha + (r.val-l.val : ℕ) * a.extension u v alpha,
    states ++ covered, rules, fun _ _ => False⟩

theorem affine_compilation {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (a : Affine V m) :
    Set.BijOn (emitted a) {x | matchesFixed a x}
      {y | feasible (compileAffine a) y} ∧
    ∀ x, matchesFixed a x → cost (compileAffine a) (emitted a x) = affineCost a x := by
  sorry

noncomputable def independentProblem {V : Type} [Fintype V] [DecidableEq V]
    (adjacent : V → V → Prop) (unitCost : Bool) : Problem (Sum V V) := by
  classical
  exact ⟨univ,
    fun x => if unitCost then 1 else x.elim (fun _ => 1) (fun _ => 2),
    univ.toList.map (fun v => ⟨{Sum.inl v, Sum.inr v}, true⟩),
    ((univ : Finset (V × V)).filter (fun (u,v) => adjacent u v)).toList.map
      (fun (u,v) => ⟨Sum.inl u, Sum.inl v, true, true⟩),
    fun _ _ => False⟩

def chosenPolar {V : Type} [Fintype V] [DecidableEq V] (s : Finset V) : Finset (Sum V V) :=
  s.image Sum.inl ∪ (univ \ s).image Sum.inr

theorem independent_set_reduction {V : Type} [Fintype V] [DecidableEq V]
    (graph : V → V → Prop) (unitCost : Bool) :
    Set.BijOn chosenPolar {s : Finset V | ∀ u ∈ s, ∀ v ∈ s, ¬ graph u v}
      {p | feasible (independentProblem graph unitCost) p} ∧
    ∀ s : Finset V, cost (independentProblem graph unitCost) (chosenPolar s) =
      if unitCost then (Fintype.card V : ℚ) else 2*Fintype.card V - (s.card : ℚ) := by
  sorry

end EventFrontiers
