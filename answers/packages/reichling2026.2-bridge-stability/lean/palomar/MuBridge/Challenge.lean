module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace MuBridge

open scoped BigOperators

structure Network (V X : Type) where
  arcs : Finset (V × V)
  root : V
  leaf : X → V

def indegree {V X : Type} [DecidableEq V] (N : Network V X) (v : V) : ℕ :=
  (N.arcs.filter (fun e => e.2 = v)).card

def outdegree {V X : Type} [DecidableEq V] (N : Network V X) (v : V) : ℕ :=
  (N.arcs.filter (fun e => e.1 = v)).card

def retic {V X : Type} [DecidableEq V] (N : Network V X) (v : V) : Prop :=
  2 ≤ indegree N v

def phylo {V X : Type} [DecidableEq V] (N : Network V X) : Prop :=
  (∃ rank : V → ℕ, ∀ u v, (u,v) ∈ N.arcs → rank u < rank v) ∧
    (∀ v, indegree N v = 0 ↔ v = N.root) ∧
    Function.Injective N.leaf ∧
    (∀ v, outdegree N v = 0 ↔ ∃ a, N.leaf a = v) ∧
    (∀ v, retic N v → outdegree N v = 1) ∧
    (∀ u v, (u,v) ∈ N.arcs → retic N u → ¬ retic N v) ∧
    (∀ v, ¬ retic N v → outdegree N v ≠ 1)

def walk {V X : Type} (N : Network V X) (k : ℕ) (s t : V)
    (f : Fin (k+1) → V) : Prop :=
  f 0 = s ∧ f (Fin.last k) = t ∧ ∀ j : Fin k, (f j.castSucc, f j.succ) ∈ N.arcs

def avoidEdgeWalk {V X : Type} (N : Network V X) (e : V × V) (k : ℕ) (s t : V)
    (f : Fin (k+1) → V) : Prop :=
  f 0 = s ∧ f (Fin.last k) = t ∧ ∀ j : Fin k,
    ((f j.castSucc, f j.succ) ∈ N.arcs ∧ (f j.castSucc, f j.succ) ≠ e) ∨
    ((f j.succ, f j.castSucc) ∈ N.arcs ∧ (f j.succ, f j.castSucc) ≠ e)

def bridge {V X : Type} (N : Network V X) (v : V) : Prop :=
  ∃ u, (u,v) ∈ N.arcs ∧ ∃ t, ¬ ∃ k f, avoidEdgeWalk N (u,v) k N.root t f

def stable {V X : Type} (N : Network V X) (v : V) (a : X) : Prop :=
  ∀ k f, walk N k N.root (N.leaf a) f → ∃ j, f j = v

def srv {V X : Type} [DecidableEq V] (N : Network V X) : Prop :=
  ∀ r, retic N r →
    ∃ c v k f, (r,c) ∈ N.arcs ∧ bridge N v ∧ walk N k c v f ∧
      ∀ j, ¬ retic N (f j)

noncomputable def pathCount {V X : Type} [Fintype V]
    (N : Network V X) (s t : V) : ℕ := by
  classical
  exact ∑ k ∈ Finset.range (Fintype.card V),
    (Finset.univ.filter (fun f : Fin (k+1) → V => walk N k s t f)).card

noncomputable def mu {V X : Type} [Fintype V] (N : Network V X) (v : V) : X → ℕ :=
  fun a => pathCount N v (N.leaf a)

noncomputable def muRepresentation {V X : Type} [Fintype V]
    (N : Network V X) (q : X → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => mu N v = q)).card

def bridgeProfile {V X : Type} [Fintype V] (N : Network V X) (q : X → ℕ) : Prop :=
  ∃ v, mu N v = q ∧ bridge N v

def stableReticProfile {V X : Type} [Fintype V] [DecidableEq V]
    (N : Network V X) (q : X → ℕ) (a : X) : Prop :=
  ∃ v, mu N v = q ∧ retic N v ∧ stable N v a

def ltCoord {X : Type} (x y : X → ℕ) : Prop :=
  (∀ a, x a ≤ y a) ∧ ∃ a, x a < y a

inductive Vertex where
  | root | upper | first | second | west | east | hybridA | hybridB | a | b | c
  deriving DecidableEq, Fintype

def model (split : Bool) : Network Vertex (Fin 3) :=
  open Vertex in {
    root := root
    leaf := ![a,b,c]
    arcs :=
      {(root,upper),(root,first),(upper,c),(west,hybridA),(west,hybridB),
        (east,hybridA),(east,hybridB),(hybridA,a),(hybridB,b)} ∪
      (if split then
        {(upper,second),(first,west),(first,hybridA),(first,hybridB),
          (second,east),(second,hybridA),(second,hybridB)}
       else {(upper,first),(first,second),(second,west),(second,east)})
  }

def blocks {k : ℕ} (bits : Fin k → Bool) :
    Network (Option (Fin k × Vertex)) (Fin k × Fin 3) :=
  {
    root := none
    leaf := fun a => some (a.1, (model (bits a.1)).leaf a.2)
    arcs := Finset.univ.biUnion (fun i : Fin k =>
      insert (none, some (i, Vertex.root))
        ((model (bits i)).arcs.image (fun e => (some (i,e.1), some (i,e.2)))))
  }

end MuBridge

namespace MuBridgeChallenge

open MuBridge

open scoped BigOperators

theorem three_leaf_collision :
    phylo (model false) ∧ phylo (model true) ∧
    srv (model false) ∧ srv (model true) ∧
    muRepresentation (model false) = muRepresentation (model true) ∧
    (∃ q, bridgeProfile (model false) q ∧ ¬ bridgeProfile (model true) q) ∧
    (∃ q a, stableReticProfile (model false) q a ∧
      ¬ stableReticProfile (model true) q a) := by
  sorry

theorem two_leaf_recovery {V W X : Type} [Fintype V] [Fintype W] [Fintype X]
    [DecidableEq V] [DecidableEq W]
    (N : Network V X) (M : Network W X) (hN : phylo N) (hM : phylo M)
    (sN : srv N) (sM : srv M) (size : Fintype.card X ≤ 2)
    (equal : muRepresentation N = muRepresentation M) :
    (∀ q, bridgeProfile N q ↔ bridgeProfile M q) ∧
    (∀ q a, stableReticProfile N q a ↔ stableReticProfile M q a) := by
  sorry

theorem independent_collisions {k : ℕ} (hk : 2 ≤ k) (bits bits' : Fin k → Bool) :
    phylo (blocks bits) ∧ srv (blocks bits) ∧
    muRepresentation (blocks bits) = muRepresentation (blocks bits') ∧
    (bits ≠ bits' → ∃ q, ¬ (bridgeProfile (blocks bits) q ↔ bridgeProfile (blocks bits') q)) := by
  sorry

theorem stable_exact_factor {V X : Type} [Fintype V] [DecidableEq V]
    (N : Network V X) (h : phylo N) (v : V) (a : X) :
    pathCount N N.root v * mu N v a ≤ mu N N.root a ∧
    (stable N v a ↔ pathCount N N.root v * mu N v a = mu N N.root a) := by
  sorry

theorem indegree_from_higher_profiles {V X : Type} [Fintype V] [DecidableEq V]
    (N : Network V X) (h : phylo N)
    (visible : ∀ r, retic N r → ∃ a, stable N r a)
    (r : V) (hr : retic N r) (a : X) (ha : stable N r a) :
    mu N N.root a =
      indegree N r * mu N r a +
        ∑ w : V, if retic N w ∧ ltCoord (mu N r) (mu N w)
          then (indegree N w - 1) * mu N w a else 0 := by
  sorry

theorem bridge_balance {V X : Type} [Fintype V] [DecidableEq V]
    (N : Network V X) (h : phylo N) (v : V) (nv : v ≠ N.root)
    (hv : ¬ retic N v) :
    bridge N v ↔ ∀ a, mu N v a =
      (if 0 < mu N v a then 1 else 0) +
        ∑ w : V, if retic N w ∧ ltCoord (mu N w) (mu N v)
          then (indegree N w - 1) * mu N w a else 0 := by
  sorry

end MuBridgeChallenge
