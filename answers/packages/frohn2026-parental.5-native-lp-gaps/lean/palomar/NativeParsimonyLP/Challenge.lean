module

public import Mathlib

/-! Networks are finite directed arc sets with numbered leaf labels.
Parental and softwired row systems use exact rational variables.
The integer domain restricts each model variable to a bit. -/

set_option autoImplicit false

@[expose] public section

namespace NativeParsimonyLP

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

def Network.Temporal (N : Network) : Prop :=
  ∃ time : ℕ → ℕ, ∀ e ∈ N.arcs,
    if e.2 ∈ N.reticulations then time e.1 = time e.2 else time e.1 < time e.2

def Network.HybridChildrenLeaves (N : Network) : Prop :=
  ∀ v ∈ N.reticulations, N.children v ⊆ N.leaves

def Network.internal (N : Network) : Finset ℕ := N.nodes \ N.leaves

def Unit (q : ℚ) : Prop := 0 ≤ q ∧ q ≤ 1

def Bit (q : ℚ) : Prop := q = 0 ∨ q = 1

structure PPS where
  a : ℕ → ℕ → ℚ
  change : ℕ → ℕ → ℚ
  leafChange : ℕ → ℚ

structure SPS where
  x : ℕ → ℕ → ℚ
  select : Arc → ℚ
  change : Arc → ℚ

def PPS.mass (p : PPS) (states : Finset ℕ) (v : ℕ) : ℚ :=
  ∑ s ∈ states, p.a v s

def PPS.feasible (p : PPS) (N : Network) (states : Finset ℕ) (label : ℕ → ℕ)
    (integral : Bool) : Prop :=
  (∀ v ∈ N.internal, ∀ s ∈ states, Unit (p.a v s) ∧
    (integral = true → Bit (p.a v s))) ∧
  (∀ v ∈ N.internal.erase N.root,
    p.mass states v ≤ ∑ u ∈ N.parents v, p.mass states u) ∧
  p.mass states N.root ≤ 1 ∧
  (∀ v ∈ N.internal.erase N.root, ∀ s ∈ states,
    Unit (p.change v s) ∧ (integral = true → Bit (p.change v s)) ∧
    p.a v s - (∑ u ∈ N.parents v, p.a u s) ≤ p.change v s) ∧
  (∀ e ∈ N.arcs, e.2 ∈ N.leaves →
    Unit (p.leafChange e.2) ∧ (integral = true → Bit (p.leafChange e.2)) ∧
    1 ≤ p.mass states e.1 ∧ 1 - p.a e.1 (label e.2) ≤ p.leafChange e.2)

def PPS.objective (p : PPS) (N : Network) (states : Finset ℕ) : ℚ :=
  (∑ v ∈ N.internal.erase N.root, ∑ s ∈ states, p.change v s) +
    ∑ v ∈ N.leaves, p.leafChange v

def SPS.feasible (p : SPS) (N : Network) (states : Finset ℕ) (label : ℕ → ℕ)
    (integral : Bool) : Prop :=
  (∀ v ∈ N.nodes, (∑ s ∈ states, p.x v s) = 1) ∧
  (∀ v ∈ N.nodes, ∀ s ∈ states, Unit (p.x v s) ∧ (integral = true → Bit (p.x v s))) ∧
  (∀ v ∈ N.leaves, p.x v (label v) = 1) ∧
  (∀ h ∈ N.reticulations, (∑ u ∈ N.parents h, p.select (u,h)) = 1) ∧
  (∀ e ∈ N.arcs, e.2 ∉ N.reticulations → p.select e = 1) ∧
  (∀ e ∈ N.arcs, Unit (p.select e) ∧ Unit (p.change e) ∧
    (integral = true → Bit (p.select e) ∧ Bit (p.change e)) ∧
    ∀ s ∈ states, |p.x e.1 s - p.x e.2 s| - (1 - p.select e) ≤ p.change e)

def SPS.objective (p : SPS) (N : Network) : ℚ := ∑ e ∈ N.arcs, p.change e

def HasValue {α : Type} (feasible : α → Prop) (objective : α → ℚ) (value : ℚ) : Prop :=
  (∃ p : α, feasible p ∧ objective p = value) ∧
  ∀ p : α, feasible p → value ≤ objective p

def PPSValue (N : Network) (states : Finset ℕ) (label : ℕ → ℕ) (bit : Bool) (q : ℚ) : Prop :=
  HasValue (fun p : PPS => p.feasible N states label bit) (fun p => p.objective N states) q

def SPSValue (N : Network) (states : Finset ℕ) (label : ℕ → ℕ) (bit : Bool) (q : ℚ) : Prop :=
  HasValue (fun p : SPS => p.feasible N states label bit) (fun p => p.objective N) q

def ValidCharacter (N : Network) (S : Finset ℕ) (label : ℕ → ℕ) : Prop :=
  (∀ v ∈ N.leaves, label v ∈ S) ∧ ∃ u ∈ N.leaves, ∃ v ∈ N.leaves, label u ≠ label v

def Frequency (N : Network) (label : ℕ → ℕ) (s : ℕ) : ℕ :=
  (N.leaves.filter fun v => label v = s).card

def MostFrequent (N : Network) (S : Finset ℕ) (label : ℕ → ℕ) (s : ℕ) : Prop :=
  s ∈ S ∧ ∀ t ∈ S, Frequency N label t ≤ Frequency N label s

def binaryStates : Finset ℕ := {0, 1}

def alternating (m : ℕ) : Network :=
  ⟨0, (Finset.range m).biUnion fun i =>
    {(4*i,4*i+1), (4*i,4*i+2), (4*i+1,4*i+2), (4*i+1,4*(i+1)), (4*i+2,4*i+3)}⟩

def alternatingLabel (v : ℕ) : ℕ :=
  if v % 4 = 3 ∧ (v / 4) % 2 = 0 then 1 else 0

def ladder (r : ℕ) (diamond : Bool) : Network :=
  ⟨0, (Finset.range r).biUnion fun i =>
    let s := 6*i
    if diamond then
      {(s,s+1), (s,s+2), (s+1,s+3), (s+2,s+3), (s+1,s+4), (s+2,s+5), (s+3,6*(i+1))}
    else
      {(s,s+1), (s,s+3), (s+1,s+3), (s+1,s+4), (s+3,6*(i+1))}⟩

def ladderLabel (r v : ℕ) : ℕ := if v = 6*r then 1 else 0

def EventSpines (j : ℕ) : Finset ℕ :=
  if (j % 6) / 2 = 0 then {0, 1} else if (j % 6) / 2 = 1 then {0, 2} else {1, 2}

def eventParent (j i : ℕ) : ℕ := 8*j + 4 + i

def lastSpineNode (i : ℕ) : ℕ → ℕ
  | 0 => if i = 0 then 0 else 1
  | j + 1 => if i ∈ EventSpines j then eventParent j i else lastSpineNode i j

def normalSpine (k : ℕ) : Network :=
  let events := 6*k
  ⟨0, insert (0,1) (
    ((Finset.range events).biUnion fun j =>
      insert (8*j+7,8*j+8) ((EventSpines j).biUnion fun i =>
        {(lastSpineNode i j, eventParent j i), (eventParent j i,8*j+7)})) ∪
    ((Finset.range 3).image fun i => (lastSpineNode i events, 8*events+4+i)))⟩

def normalLabel (k v : ℕ) : ℕ :=
  if v % 8 = 0 ∧ 0 < v ∧ v ≤ 48*k ∧ (v/8 - 1) % 2 = 1 then 1 else 0

def zeroExample : Network :=
  ⟨0, {(0,1),(0,2),(1,3),(1,4),(2,3),(2,4),(3,5),(5,6),(5,7),(4,8)}⟩

def zeroLabel (v : ℕ) : ℕ := if v = 8 then 1 else 0

end NativeParsimonyLP

namespace NativeParsimonyLPChallenge

open NativeParsimonyLP

theorem alternating_spine_exact (m : ℕ) (hm : 2 ≤ m) :
    LevelOne (alternating m) ∧ (alternating m).TreeChild ∧
    (alternating m).HybridChildrenLeaves ∧ (alternating m).leaves.card = m+1 ∧
    PPSValue (alternating m) binaryStates alternatingLabel false (1/2) ∧
    SPSValue (alternating m) binaryStates alternatingLabel false (1/2) ∧
    PPSValue (alternating m) binaryStates alternatingLabel true (((m+1)/2 : ℕ) : ℚ) ∧
    SPSValue (alternating m) binaryStates alternatingLabel true (((m+1)/2 : ℕ) : ℚ) := by
  sorry

theorem sps_general_lower (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (p : SPS) (hp : p.feasible N S label false) :
    (1/2 : ℚ) ≤ p.objective N := by
  sorry

theorem sps_frequency_ratio (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (s : ℕ) (hs : MostFrequent N S label s)
    (ip lp : ℚ) (hi : SPSValue N S label true ip) (hl : SPSValue N S label false lp) :
    ip ≤ 2 * ((N.leaves.card - Frequency N label s : ℕ) : ℚ) * lp := by
  sorry

theorem sps_binary_ratio (N : Network) (hN : N.TreeChild) (label : ℕ → ℕ)
    (hc : ValidCharacter N binaryStates label) (ip lp : ℚ)
    (hi : SPSValue N binaryStates label true ip)
    (hl : SPSValue N binaryStates label false lp) :
    ip ≤ 2 * ((N.leaves.card / 2 : ℕ) : ℚ) * lp := by
  sorry

theorem normal_spines_gap (k : ℕ) (hk : 1 ≤ k) :
    (normalSpine k).Normal ∧ (normalSpine k).Temporal ∧
    (normalSpine k).HybridChildrenLeaves ∧
    PPSValue (normalSpine k) binaryStates (normalLabel k) false (3/2) ∧
    SPSValue (normalSpine k) binaryStates (normalLabel k) false (3/2) ∧
    (∃ ip : ℚ, (k : ℚ) ≤ ip ∧ ip ≤ (k : ℚ)+2 ∧
      PPSValue (normalSpine k) binaryStates (normalLabel k) true ip) ∧
    (∃ ip : ℚ, (k : ℚ) ≤ ip ∧ ip ≤ (k : ℚ)+2 ∧
      SPSValue (normalSpine k) binaryStates (normalLabel k) true ip) := by
  sorry

theorem ladder_pps_exact (r : ℕ) (hr : 2 ≤ r) (diamond : Bool) :
    LevelOne (ladder r diamond) ∧ (ladder r diamond).TreeChild ∧
    (ladder r diamond).reticulations.card = r ∧
    (diamond = true → (ladder r diamond).Normal ∧ (ladder r diamond).Temporal) ∧
    PPSValue (ladder r diamond) binaryStates (ladderLabel r) true 1 ∧
    PPSValue (ladder r diamond) binaryStates (ladderLabel r) false
      ((if diamond then 2 else 1) / (2 : ℚ)^r) := by
  sorry

theorem pps_general_lower (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (p : PPS) (hp : p.feasible N S label false) :
    1 / (2 : ℚ)^N.reticulations.card ≤ p.objective N S := by
  sorry

theorem pps_frequency_ratio (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (s : ℕ) (hs : MostFrequent N S label s)
    (ip lp : ℚ) (hi : PPSValue N S label true ip) (hl : PPSValue N S label false lp) :
    ip ≤ ((N.leaves.card - Frequency N label s : ℕ) : ℚ) *
      (2 : ℚ)^N.reticulations.card * lp := by
  sorry

theorem binary_pps_reticulation_ratio (N : Network) (hN : N.TreeChild) (label : ℕ → ℕ)
    (hc : ValidCharacter N binaryStates label) (ip lp : ℚ)
    (hi : PPSValue N binaryStates label true ip)
    (hl : PPSValue N binaryStates label false lp) :
    ip ≤ (1 + (N.reticulations.card : ℚ) * (2 : ℚ)^N.reticulations.card) * lp := by
  sorry

theorem unrestricted_zero_gap :
    zeroExample.Binary ∧ PPSValue zeroExample binaryStates zeroLabel false 0 ∧
    SPSValue zeroExample binaryStates zeroLabel false 0 ∧
    PPSValue zeroExample binaryStates zeroLabel true 1 ∧
    SPSValue zeroExample binaryStates zeroLabel true 1 := by
  sorry

end NativeParsimonyLPChallenge
