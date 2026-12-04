module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
Parental lineage sets yield symmetric pairwise costs.
The binary energy uses integer weights at twice the parsimony scale. -/

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

abbrev Arc := ℕ × ℕ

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

abbrev Character := ℕ → ℕ
abbrev Lineage := ℕ → Finset ℕ
abbrev Assignment := ℕ → Bool

def SemiSimplex (N : Network) : Prop :=
  N.TreeChild ∧ ∀ h ∈ N.reticulations, ∀ k ∈ N.reticulations,
    ¬ Relation.TransGen (arcRel N.arcs) h k

def treeArc (N : Network) (u v : ℕ) : Prop := (u,v) ∈ N.arcs ∧ v ∉ N.reticulations

noncomputable def rootComponent (N : Network) : Finset ℕ := by
  classical
  exact N.nodes.filter (Relation.ReflTransGen (treeArc N) N.root)

noncomputable def pendant (N : Network) (h : ℕ) : Finset ℕ := by
  classical
  exact N.nodes.filter (Relation.ReflTransGen (treeArc N) h)

def rootedLabeling (N : Network) (S : Finset ℕ) (label x : Character) : Prop :=
  (∀ v ∈ rootComponent N, x v ∈ S) ∧
    ∀ v ∈ rootComponent N, v ∈ N.leaves → x v = label v

def incoming (N : Network) (A : Lineage) (v : ℕ) : Finset ℕ :=
  (N.parents v).biUnion A

def charge (N : Network) (A : Lineage) (v : ℕ) : ℕ :=
  (A v \ incoming N A v).card

def validLineage (N : Network) (S : Finset ℕ) (label : Character) (A : Lineage) : Prop :=
  (A N.root).card = 1 ∧
  (∀ v ∈ N.nodes, (A v).Nonempty ∧ A v ⊆ S) ∧
  (∀ v ∈ N.leaves, A v = {label v}) ∧
  (∀ v ∈ N.nodes.erase N.root, (A v).card ≤ ∑ u ∈ N.parents v, (A u).card)

def ppsCost (N : Network) (A : Lineage) : ℕ :=
  ∑ v ∈ N.nodes.erase N.root, charge N A v

def agreement (N : Network) (x : Character) (A : Lineage) : Prop :=
  ∀ v ∈ rootComponent N, A v = {x v}

def attainableMinimum {α : Type} (predicate : α → Prop) (cost : α → ℕ) (value : ℕ) :
    Prop :=
  (∃ x, predicate x ∧ cost x = value) ∧ ∀ x, predicate x → value ≤ cost x

def pendantFeasible (N : Network) (S : Finset ℕ) (label : Character) (h : ℕ)
    (A : Lineage) : Prop :=
  (A h).card ≤ 2 ∧
  (∀ v ∈ pendant N h, (A v).Nonempty ∧ A v ⊆ S) ∧
  (∀ v ∈ pendant N h, v ∈ N.leaves → A v = {label v}) ∧
  (∀ v ∈ (pendant N h).erase h, (A v).card ≤ ∑ u ∈ N.parents v, (A u).card)

def pendantCost (N : Network) (h a b : ℕ) (A : Lineage) : ℕ :=
  (A h \ ({a,b} : Finset ℕ)).card + ∑ v ∈ (pendant N h).erase h, charge N A v

def BoundaryTables (N : Network) (S : Finset ℕ) (label : Character)
    (table : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ h ∈ N.reticulations, ∀ a ∈ S, ∀ b ∈ S,
    attainableMinimum (pendantFeasible N S label h) (pendantCost N h a b) (table h a b)

noncomputable def rootCost (N : Network) (x : Character) : ℕ :=
  ∑ e ∈ N.arcs.filter (fun e => e.2 ∈ rootComponent N), if x e.1 = x e.2 then 0 else 1

noncomputable def tableCost (N : Network) (table : ℕ → ℕ → ℕ → ℕ) (x : Character) : ℕ :=
  ∑ h ∈ N.reticulations, table h
    (x ((N.parents h).toList.headD 0)) (x ((N.parents h).toList.getLast?.getD 0))

def binaryStates : Finset ℕ := {0,1}

noncomputable def hasColor (N : Network) (label : Character) (h s : ℕ) : ℕ := by
  classical
  exact if ∃ v ∈ pendant N h, v ∈ N.leaves ∧ label v = s then 1 else 0

noncomputable def binaryTable (N : Network) (label : Character) (h a b : ℕ) : ℕ :=
  if a = b then hasColor N label h (1-a) else 0

noncomputable def free (N : Network) : Finset ℕ := rootComponent N \ N.leaves

def bitVal (p : Bool) : ℕ := if p then 1 else 0

def completeBits (N : Network) (label : Character) (x : Assignment) (v : ℕ) : ℕ :=
  if v ∈ N.leaves then label v else bitVal (x v)

structure Energy where
  vertices : Finset ℕ
  unary : ℕ → Bool → ℤ
  weight : Arc → ℤ
  offset : ℤ

def Energy.edges (E : Energy) : Finset Arc :=
  (E.vertices.product E.vertices).filter fun e => e.1 < e.2 ∧ E.weight e ≠ 0

def Energy.eval (E : Energy) (x : Assignment) : ℤ :=
  E.offset + (∑ v ∈ E.vertices, E.unary v (x v)) +
    ∑ e ∈ E.edges, if x e.1 = x e.2 then 0 else E.weight e

noncomputable def signedReduction (N : Network) (label : Character) : Energy where
  vertices := free N
  offset := ∑ h ∈ N.reticulations, 2 * (hasColor N label h 1 : ℤ)
  unary := fun v t =>
    (∑ w ∈ N.children v ∩ N.leaves, if label w = bitVal t then 0 else 2) +
    (if t then
      ∑ h ∈ N.reticulations.filter (fun h => v ∈ N.parents h),
        (hasColor N label h 0 : ℤ) - (hasColor N label h 1 : ℤ)
     else 0)
  weight := fun e =>
    (if e ∈ N.arcs ∨ (e.2,e.1) ∈ N.arcs then 2 else 0) -
      ∑ h ∈ N.reticulations.filter (fun h => N.parents h = {e.1,e.2}),
        (hasColor N label h 1 : ℤ) + (hasColor N label h 0 : ℤ)

def Balanced (E : Energy) : Prop :=
  ∃ flip : Assignment, ∀ e ∈ E.edges, (flip e.1 ≠ flip e.2 ↔ E.weight e < 0)

def agreeOn (U : Finset ℕ) (x y : Assignment) : Prop :=
  ∀ v ∈ U, x v = y v

def flipped (p x : Assignment) : Assignment := fun v => (p v).xor (x v)

def MetricRepresentation (E : Energy) : Prop :=
  ∃ p : Assignment, ∃ H : Energy, ∃ offset : ℤ,
    E.vertices ⊆ H.vertices ∧ (∀ e ∈ H.edges, 0 ≤ H.weight e) ∧
    (∀ v ∈ H.vertices, ∀ b : Bool, 0 ≤ H.unary v b) ∧
    ∀ x : Assignment,
      (∃ y, agreeOn E.vertices x y ∧ E.eval (flipped p x) = offset + H.eval y) ∧
      ∀ y, agreeOn E.vertices x y → E.eval (flipped p x) ≤ offset + H.eval y

def removeEdges (E : Energy) (D : Finset Arc) : Energy :=
  { E with weight := fun e => if e ∈ D then 0 else E.weight e }

end SignedParsimony

namespace SignedParsimonyChallenge

open SignedParsimony

theorem exact_boundary_tables (N : Network) (hN : SemiSimplex N) (S : Finset ℕ)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ S)
    (x : Character) (hx : rootedLabeling N S label x) :
    ∃ V : ℕ → ℕ → ℕ → ℕ, BoundaryTables N S label V ∧
      attainableMinimum (fun A => validLineage N S label A ∧ agreement N x A)
        (ppsCost N) (rootCost N x + tableCost N V x) := by
  sorry

theorem binary_boundary_table (N : Network) (hN : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    BoundaryTables N binaryStates label (binaryTable N label) := by
  sorry

theorem binary_signed_exact (N : Network) (hN : SemiSimplex N) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) (x : Assignment) :
    ∃ minimum : ℕ,
      attainableMinimum
        (fun A => validLineage N binaryStates label A ∧ agreement N (completeBits N label x) A)
        (ppsCost N) minimum ∧
      (signedReduction N label).eval x = 2 * (minimum : ℤ) := by
  sorry

theorem balanced_iff_metric_representation (E : Energy) :
    Balanced E ↔ MetricRepresentation E := by
  sorry

theorem branch_on_balance_deletion (E : Energy) (D : Finset Arc) (hD : D ⊆ E.edges)
    (hbalance : Balanced (removeEdges E D)) :
    ∃ U : Finset ℕ, U ⊆ E.vertices ∧ U.card ≤ D.card ∧
      ∀ pinned : Assignment, ∃ H : Energy, Balanced H ∧ H.vertices = E.vertices \ U ∧
        ∀ x, agreeOn U x pinned → E.eval x = H.eval x := by
  sorry

theorem negative_pairs_matching (N : Network) (hs : SemiSimplex N)
    (label : Character) (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    let E := signedReduction N label
    ∀ e ∈ E.edges, E.weight e < 0 → ∀ f ∈ E.edges, E.weight f < 0 →
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f := by
  sorry

theorem normal_unbalanced (N : Network) (hn : N.Normal) (hs : SemiSimplex N)
    (hr : N.reticulations.Nonempty) (label : Character)
    (valid : ∀ v ∈ N.leaves, label v ∈ binaryStates) :
    ¬ Balanced (signedReduction N label) := by
  sorry

end SignedParsimonyChallenge
