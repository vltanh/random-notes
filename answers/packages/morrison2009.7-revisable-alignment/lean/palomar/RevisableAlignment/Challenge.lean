import Mathlib

namespace RevisableAlignment

open scoped BigOperators

abbrev Column (n : ℕ) := Fin n → Option ℕ
abbrev Alignment (n : ℕ) := List (Column n)
abbrev Residue (n : ℕ) := Fin n × ℕ

variable {n : ℕ}

structure Input (n : ℕ) where
  old : Finset (Fin n)
  frozen : Finset (Fin n)
  frozen_old : frozen ⊆ old
  scaffold : Alignment n
  lengths : Fin n → ℕ
  substitution : Residue n → Residue n → ℤ
  opening : Fin n → Fin n → ℤ
  extension : Fin n → Fin n → ℤ
  oldHomology : Residue n → Residue n → Bool
  lost : Residue n → Residue n → ℤ
  gained : Residue n → Residue n → ℤ
  band : ℕ → (Fin n → ℕ) → Prop

inductive Direction
  | flush | first | second
  deriving DecidableEq

def hasLetters (column : Column n) : Prop := ∃ i, (column i).isSome = true

def restrictColumn (u : Finset (Fin n)) (c : Column n) : Column n :=
  fun i => if i ∈ u then c i else none

noncomputable def project (u : Finset (Fin n)) (p : Alignment n) : Alignment n := by
  classical
  exact (p.map (restrictColumn u)).filter fun c => decide (hasLetters c)

def row (p : Alignment n) (i : Fin n) : List ℕ := p.filterMap fun c => c i

def lastColumn (i : Fin n) : Alignment n → ℕ
  | [] => 0
  | c :: p =>
      let later := lastColumn i p
      if later = 0 then (if (c i).isSome then 1 else 0) else later + 1

noncomputable def compact (stamp : Fin n → ℕ) (i : Fin n) : ℕ :=
  ((Finset.univ.image stamp).filter fun x => x < stamp i).card

noncomputable def shape (p : Alignment n) : Fin n → ℕ := compact (fun i => lastColumn i p)

def shapeDirection (ranks : Fin n → ℕ) (i j : Fin n) : Direction :=
  if ranks j < ranks i then .first else if ranks i < ranks j then .second else .flush

def projectedDirection (p : Alignment n) (i j : Fin n) : Direction :=
  match p.reverse.find? (fun c => (c i).isSome || (c j).isSome) with
  | none => .flush
  | some c => if (c i).isSome then (if (c j).isSome then .flush else .first) else .second

noncomputable def scaffoldValid (I : Input n) : Prop :=
  project I.frozen I.scaffold = I.scaffold ∧
  ∀ i ∈ I.frozen, row I.scaffold i = List.range (I.lengths i)

noncomputable def literalPrefix (I : Input n) (j : ℕ) (count : Fin n → ℕ)
    (p : Alignment n) : Prop :=
  project I.frozen p = I.scaffold.take j ∧
  (∀ c ∈ p, hasLetters c) ∧ (∀ i, row p i = List.range (count i))

noncomputable def obeysBand (I : Input n) (p : Alignment n) : Prop :=
  ∀ m ≤ p.length, I.band (project I.frozen (p.take m)).length
    (fun i => (row (p.take m) i).length)

noncomputable def feasible (I : Input n) (p : Alignment n) : Prop :=
  literalPrefix I I.scaffold.length I.lengths p ∧ obeysBand I p

structure State (n : ℕ) where
  scaffoldPrefix : ℕ
  counts : Fin n → ℕ
  ranks : Fin n → ℕ

def start : State n := ⟨0, fun _ => 0, fun _ => 0⟩

def terminal (I : Input n) (u : State n) : Prop :=
  u.scaffoldPrefix = I.scaffold.length ∧ u.counts = I.lengths

noncomputable def next (I : Input n) (u : State n) (c : Column n) : State n := by
  classical
  exact ⟨u.scaffoldPrefix + (if hasLetters (restrictColumn I.frozen c) then 1 else 0),
    (fun i => u.counts i + (if (c i).isSome then 1 else 0)),
    compact (fun i => if (c i).isSome then n else u.ranks i)⟩

noncomputable def edge (I : Input n) (u : State n) (c : Column n) : Prop :=
  hasLetters c ∧
  (∀ i x, c i = some x → x = u.counts i ∧ x < I.lengths i) ∧
  (hasLetters (restrictColumn I.frozen c) →
    I.scaffold[u.scaffoldPrefix]? = some (restrictColumn I.frozen c)) ∧
  I.band (next I u c).scaffoldPrefix (next I u c).counts

inductive Walk (I : Input n) : State n → Alignment n → State n → Prop
  | nil (u : State n) : Walk I u [] u
  | cons {u v : State n} {c : Column n} {p : Alignment n}
      (step : edge I u c) (rest : Walk I (next I u c) p v) : Walk I u (c :: p) v

noncomputable def affinePair (I : Input n) (i j : Fin n) : Direction → Alignment n → ℤ
  | _, [] => 0
  | d, c :: p => match c i, c j with
    | none, none => affinePair I i j d p
    | some x, some y => I.substitution (i, x) (j, y) + affinePair I i j .flush p
    | some _, none => I.extension i j + (if d = .first then 0 else I.opening i j) +
        affinePair I i j .first p
    | none, some _ => I.extension j i + (if d = .second then 0 else I.opening j i) +
        affinePair I i j .second p

noncomputable def variablePairs (I : Input n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (p.1 ∉ I.frozen ∨ p.2 ∉ I.frozen)

noncomputable def homologyCharge (I : Input n) (i j : Fin n) (x y : ℕ) : ℤ :=
  if i ∈ I.old ∧ j ∈ I.old then
    if I.oldHomology (i, x) (j, y) then -I.lost (i, x) (j, y) else I.gained (i, x) (j, y)
  else 0

noncomputable def pairCharge (I : Input n) (d : Direction) (i j : Fin n) (c : Column n) : ℤ :=
  match c i, c j with
  | none, none => 0
  | some x, some y => I.substitution (i, x) (j, y) + homologyCharge I i j x y
  | some _, none => I.extension i j + (if d = .first then 0 else I.opening i j)
  | none, some _ => I.extension j i + (if d = .second then 0 else I.opening j i)

noncomputable def charge (I : Input n) (u : State n) (c : Column n) : ℤ :=
  (variablePairs I).sum fun ij => pairCharge I (shapeDirection u.ranks ij.1 ij.2) ij.1 ij.2 c

noncomputable def walkCost (I : Input n) : State n → Alignment n → ℤ
  | _, [] => 0
  | u, c :: p => charge I u c + walkCost I (next I u c) p

noncomputable def literalReducedCost (I : Input n) (p : Alignment n) : ℤ :=
  (variablePairs I).sum fun ij => affinePair I ij.1 ij.2 .flush p +
    (p.map fun c => match c ij.1, c ij.2 with
      | some x, some y => homologyCharge I ij.1 ij.2 x y
      | _, _ => 0).sum

noncomputable def minimum (s : Set ℤ) : WithTop ℤ := by
  classical
  exact if s.Nonempty then (sInf s : ℤ) else ⊤

noncomputable def forward (I : Input n) (u : State n) : WithTop ℤ :=
  minimum {v | ∃ p, Walk I start p u ∧ walkCost I start p = v}

noncomputable def backward (I : Input n) (u : State n) : WithTop ℤ :=
  minimum {v | ∃ p t, Walk I u p t ∧ terminal I t ∧ walkCost I u p = v}

def emits (c : Column n) (x : Residue n) : Prop := c x.1 = some x.2

def retains (p : Alignment n) (x y : Residue n) : Prop := ∃ c ∈ p, emits c x ∧ emits c y

noncomputable def pairFullCost (I : Input n) (p : Alignment n) (i j : Fin n) : ℤ :=
  affinePair I i j .flush p + (Finset.range (I.lengths i)).sum (fun x =>
    (Finset.range (I.lengths j)).sum fun y =>
      if i ∈ I.old ∧ j ∈ I.old then
        if I.oldHomology (i, x) (j, y) then
          if retains p (i, x) (j, y) then 0 else I.lost (i, x) (j, y)
        else if retains p (i, x) (j, y) then I.gained (i, x) (j, y) else 0
      else 0)

noncomputable def literalFullCost (I : Input n) (p : Alignment n) : ℤ :=
  (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2).sum
    fun ij => pairFullCost I p ij.1 ij.2

noncomputable def fixedCost (I : Input n) : ℤ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ ij.1 ∈ I.frozen ∧ ij.2 ∈ I.frozen).sum
      (fun ij => pairFullCost I I.scaffold ij.1 ij.2) +
  (variablePairs I).sum (fun ij => (Finset.range (I.lengths ij.1)).sum (fun x =>
    (Finset.range (I.lengths ij.2)).sum fun y =>
      if ij.1 ∈ I.old ∧ ij.2 ∈ I.old ∧ I.oldHomology (ij.1, x) (ij.2, y) = true
      then I.lost (ij.1, x) (ij.2, y) else 0))

noncomputable def pivotMinimum (I : Input n) (x y : Residue n) (keep : Prop) : WithTop ℤ := by
  classical
  let values := {z : ℤ | ∃ u v : State n, ∃ c : Column n,
    edge I u c ∧ v = next I u c ∧ emits c x ∧ (emits c y ↔ keep) ∧
    (z : WithTop ℤ) = forward I u + (charge I u c : WithTop ℤ) + backward I v}
  exact minimum values

def delannoy (r h : ℕ) : ℕ :=
  (Finset.range (min r h + 1)).sum fun q => Nat.choose r q * Nat.choose h q * 2^q

def stirling : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | a + 1, h + 1 => (h + 1) * stirling a (h + 1) + stirling a h

def shapeCount (r a : ℕ) : ℕ :=
  (Finset.range (a + 1)).sum fun h => Nat.factorial h * stirling a h * delannoy r h

noncomputable def frozenAnchors (I : Input n) (j : ℕ) : ℕ :=
  ((I.frozen.image fun i => lastColumn i (I.scaffold.take j)).erase 0).card

noncomputable def activeAnchors (I : Input n) (count : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i => i ∉ I.frozen ∧ count i ≠ 0).card

theorem last_shape_gives_projected_direction (p : Alignment n) (i j : Fin n) :
    shapeDirection (shape p) i j = projectedDirection p i j := by
  sorry

theorem complete_walk_iff_feasible (I : Input n) (hv : scaffoldValid I)
    (origin : I.band 0 (fun _ => 0)) (p : Alignment n) :
    (∃ t, Walk I start p t ∧ terminal I t) ↔ feasible I p := by
  sorry

theorem path_charge_equals_column_score (I : Input n) (hv : scaffoldValid I)
    (p : Alignment n) (u : State n) (h : Walk I start p u) :
    walkCost I start p = literalReducedCost I p := by
  sorry

theorem restoration_of_full_cost (I : Input n) (p : Alignment n) (h : feasible I p) :
    literalFullCost I p = fixedCost I + literalReducedCost I p := by
  sorry

theorem exact_extension (I : Input n) (hv : scaffoldValid I)
    (origin : I.band 0 (fun _ => 0)) :
    backward I start = minimum {v | ∃ p, feasible I p ∧ literalReducedCost I p = v} := by
  sorry

theorem fixed_prefix_shape_count (I : Input n) (hv : scaffoldValid I)
    (j : ℕ) (hj : j ≤ I.scaffold.length) (count : Fin n → ℕ)
    (hf : ∀ i ∈ I.frozen, count i = (row (I.scaffold.take j) i).length)
    (ha : ∀ i, count i ≤ I.lengths i) :
    {s : Fin n → ℕ | ∃ p, literalPrefix I j count p ∧ shape p = s}.ncard =
      shapeCount (frozenAnchors I j) (activeAnchors I count) := by
  sorry

theorem all_homology_margins (I : Input n) (hv : scaffoldValid I)
    (origin : I.band 0 (fun _ => 0)) (x y : Residue n) (keep : Prop)
    (active : x.1 ∉ I.frozen) (distinct : x.1 ≠ y.1) :
    pivotMinimum I x y keep = minimum {v | ∃ p, feasible I p ∧
      (retains p x y ↔ keep) ∧ literalReducedCost I p = v} := by
  sorry

theorem full_anchor_resets_affine (I : Input n) (left right : Alignment n)
    (c : Column n) (i j : Fin n) (x y : ℕ) (hx : c i = some x) (hy : c j = some y) :
    affinePair I i j .flush (left ++ c :: right) = affinePair I i j .flush left +
      I.substitution (i, x) (j, y) + affinePair I i j .flush right := by
  sorry

end RevisableAlignment
