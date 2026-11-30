module

public import Mathlib

@[expose] public section

noncomputable section

namespace PathAttachment

structure Atom where
  edge : ℕ
  left : ℝ
  right : ℝ

def Atom.Positive (a : Atom) : Prop := 0 < a.left ∧ 0 < a.right

def Atom.weight (a : Atom) : ℝ := a.left + a.right

def Atom.point (t : ℕ → ℝ) (a : Atom) : ℝ :=
  (a.left * t a.edge + a.right * t (a.edge + 1)) / a.weight

def Atom.mass (a : Atom) (j : ℕ) : ℝ :=
  (if j = a.edge then a.left else 0) +
  (if j = a.edge + 1 then a.right else 0)

def Atom.prefix (a : Atom) (j : ℕ) : ℝ :=
  (if a.edge ≤ j then a.left else 0) +
  (if a.edge + 1 ≤ j then a.right else 0)

def Atom.potential (t : ℕ → ℝ) (a : Atom) (j : ℕ) : ℝ :=
  a.left * |t a.edge - t j| + a.right * |t (a.edge + 1) - t j|

def Valid {ι : Type*} (n : ℕ) (A : ι → Atom) : Prop :=
  ∀ i, (A i).Positive ∧ (A i).edge < n

def weight {ι : Type*} [Fintype ι] (A : ι → Atom) : ℝ := ∑ i, (A i).weight

def mass {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ := ∑ i, (A i).mass j

def prefix {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ := ∑ i, (A i).prefix j

def potential {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (A : ι → Atom) (j : ℕ) : ℝ :=
  ∑ i, (A i).potential t j

def profile {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (c : ℝ) (A : ι → Atom) (j : ℕ) : ℝ :=
  c + potential t A j

def slope {ι : Type*} [Fintype ι] (t : ℕ → ℝ) (c : ℝ) (A : ι → Atom) (j : ℕ) : ℝ :=
  (profile t c A (j + 1) - profile t c A j) / (t (j + 1) - t j)

def Separated (W : Finset ℕ) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j → i + 1 < j ∨ j + 1 < i

def Incident (a : Atom) (j : ℕ) : Prop := j = a.edge ∨ j = a.edge + 1

def Covers (p : ℕ → ℝ) (C : Finset ℕ) : Prop :=
  (∀ j, 0 ≤ p j) ∧
  (∀ i ∈ C, 0 < p i ∧ 0 < p (i + 1)) ∧
  (∀ j, 0 < p j → j ∈ C ∨ (0 < j ∧ j - 1 ∈ C))

def incidence (C : Finset ℕ) (j : ℕ) : ℝ :=
  (if j ∈ C then 1 else 0) + (if 0 < j ∧ j - 1 ∈ C then 1 else 0)

def coverAtom (p : ℕ → ℝ) (C : Finset ℕ) (i : C) : Atom where
  edge := i.val
  left := p i.val / incidence C i.val
  right := p (i.val + 1) / incidence C (i.val + 1)

structure RunSystem (b n : ℕ) (p : ℕ → ℝ) where
  start : Fin b → ℕ
  length : Fin b → ℕ
  length_pos : ∀ i, 0 < length i
  bound : ∀ i, start i + length i ≤ n + 1
  separated : ∀ i j, i ≠ j →
    start i + length i < start j ∨ start j + length j < start i
  nonneg : ∀ j, 0 ≤ p j
  support : ∀ j, 0 < p j ↔ ∃ i, start i ≤ j ∧ j < start i + length i

def RunSystem.cost {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : ℕ :=
  ∑ i, (R.length i + 1) / 2

def RunSystem.Slot {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) :=
  Σ i : Fin b, Fin ((R.length i + 1) / 2)

def RunSystem.mark {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (z : R.Slot) : ℕ := R.start z.1 + 2 * z.2.val

def RunSystem.edge {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (z : R.Slot) : ℕ := R.start z.1 + min (2 * z.2.val) (R.length z.1 - 2)

def RunSystem.marks {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : Finset ℕ :=
  Finset.univ.image R.mark

def RunSystem.edges {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : Finset ℕ :=
  Finset.univ.image R.edge

def rawSlope (t f : ℕ → ℝ) (j : ℕ) : ℝ :=
  (f (j + 1) - f j) / (t (j + 1) - t j)

def decode (n : ℕ) (t f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then (1 + rawSlope t f 0) / 2
  else if j < n then (rawSlope t f j - rawSlope t f (j - 1)) / 2
  else if j = n then (1 - rawSlope t f (n - 1)) / 2 else 0

def decodedStem (n : ℕ) (t f : ℕ → ℝ) : ℝ :=
  (f 0 + f n - (t n - t 0)) / 2

def NoIsolated (p : ℕ → ℝ) : Prop :=
  ∀ j, 0 < p j → (0 < j ∧ 0 < p (j - 1)) ∨ 0 < p (j + 1)

def positiveEdges (n : ℕ) (p : ℕ → ℝ) : Finset ℕ :=
  (Finset.range n).filter (fun i => 0 < p i ∧ 0 < p (i + 1))

def centeredIndex (m : ℕ) (i : Fin m) : ℝ := 2 * (i.val : ℝ) + 1 - (m : ℝ)

def splitEpsilon (a : Atom) (m : ℕ) : ℝ := min a.left a.right / ((m : ℝ) + 1)

def splitAtom (a : Atom) (m : ℕ) (i : Fin m) : Atom where
  edge := a.edge
  left := (a.left + splitEpsilon a m * centeredIndex m i) / (m : ℝ)
  right := (a.right - splitEpsilon a m * centeredIndex m i) / (m : ℝ)

def RefinedIndex {ι : Type*} (i : ι) (m : ℕ) := {j : ι // j ≠ i} ⊕ Fin m

def refinedAtoms {ι : Type*} (A : ι → Atom) (i : ι) (m : ℕ) :
    RefinedIndex i m → Atom := Sum.elim (fun j => A j.val) (splitAtom (A i) m)

def uniformMass (L : ℕ) (j : ℕ) : ℝ :=
  if j < L then 1 / (L : ℝ) else 0

def uniformRun (L : ℕ) (hL : 0 < L) :
    RunSystem 1 (L - 1) (uniformMass L) where
  start := fun _ => 0
  length := fun _ => L
  length_pos := fun _ => hL
  bound := by intro i; omega
  separated := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  nonneg := by
    intro j
    unfold uniformMass
    split_ifs <;> positivity
  support := by
    intro j
    constructor
    · intro hp
      have hj : j < L := by
        by_contra h
        simp [uniformMass, h] at hp
      exact ⟨0, Nat.zero_le j, by simpa using hj⟩
    · rintro ⟨i, hi0, hi1⟩
      change 0 < uniformMass L j
      have hj : j < L := by simpa using hi1
      rw [uniformMass, if_pos hj]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr hL)

inductive VertexRole where
  | source
  | branch
  | hybrid
  | sink
  deriving DecidableEq

noncomputable def inDegree {V : Type*} [Fintype V]
    (arc : V → V → Prop) (v : V) : ℕ := by
  classical
  exact ∑ u, if arc u v then 1 else 0

noncomputable def outDegree {V : Type*} [Fintype V]
    (arc : V → V → Prop) (v : V) : ℕ := by
  classical
  exact ∑ u, if arc v u then 1 else 0

noncomputable def roleCount {V : Type*} [Fintype V]
    (role : V → VertexRole) (r : VertexRole) : ℕ := by
  classical
  exact ∑ v, if role v = r then 1 else 0

def requiredIn : VertexRole → ℕ
  | .source => 0
  | .branch => 1
  | .hybrid => 2
  | .sink => 1

def requiredOut : VertexRole → ℕ
  | .source => 1
  | .branch => 2
  | .hybrid => 1
  | .sink => 0

def BinaryDegrees {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole) : Prop :=
  ∀ v, inDegree arc v = requiredIn (role v) ∧
       outDegree arc v = requiredOut (role v)

def ladderNatArc (k u v : ℕ) : Prop :=
  (u < k ∧ v = k + (u - 1)) ∨
    (k ≤ u ∧ u + 1 < 2 * k ∧ v = u + 1)

def ladderArc (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  ladderNatArc k u.val v.val

def ladderRole (k : ℕ) (v : Fin (2 * k)) : VertexRole :=
  if v.val < k then .source
  else if v.val + 1 < 2 * k then .hybrid else .sink

def physicalAtom (t : ℕ → ℝ) (e : ℕ) (w z : ℝ) : Atom where
  edge := e
  left := w * (t (e + 1) - z) / (t (e + 1) - t e)
  right := w * (z - t e) / (t (e + 1) - t e)

inductive Route (ι : Type*) where
  | source : ι → Route ι
  | pass : ℝ → Route ι → Route ι
  | mix : ℝ → Route ι → Route ι → Route ι

def Route.Valid {ι : Type*} : Route ι → Prop
  | .source _ => True
  | .pass len r => 0 < len ∧ r.Valid
  | .mix g r s => 0 < g ∧ g < 1 ∧ r.Valid ∧ s.Valid

noncomputable def Route.mass {ι : Type*} (r : Route ι) (i : ι) : ℝ := by
  classical
  exact match r with
  | .source j => if i = j then 1 else 0
  | .pass _ s => s.mass i
  | .mix g s t => g * s.mass i + (1 - g) * t.mass i

def Route.meanLength {ι : Type*} : Route ι → ℝ
  | .source _ => 0
  | .pass len r => len + r.meanLength
  | .mix g r s => g * r.meanLength + (1 - g) * s.meanLength

def Route.distance {ι : Type*} (z : ι → ℝ) (x : ℝ) : Route ι → ℝ
  | .source i => |z i - x|
  | .pass len r => len + r.distance z x
  | .mix g r s => g * r.distance z x + (1 - g) * s.distance z x

noncomputable def Route.sites {ι : Type*} : Route ι → Finset ι := by
  classical
  exact fun r => match r with
  | .source i => {i}
  | .pass _ s => s.sites
  | .mix _ s t => s.sites ∪ t.sites

inductive RankedStep {N : ℕ} (v : Fin N) where
  | source
  | pass (p : Fin N) (before : p.val < v.val) (len : ℝ)
  | mix (p q : Fin N) (beforeP : p.val < v.val) (beforeQ : q.val < v.val)
      (lenP lenQ gamma : ℝ)

def RankedStep.Valid {N : ℕ} {v : Fin N} : RankedStep v → Prop
  | .source => True
  | .pass _ _ len => 0 < len
  | .mix p q _ _ lenP lenQ gamma =>
      p ≠ q ∧ 0 < lenP ∧ 0 < lenQ ∧ 0 < gamma ∧ gamma < 1

def dagSource {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (v : Fin N) : Prop :=
  match P v with
  | .source => True
  | _ => False

def dagArc {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (u v : Fin N) : Prop :=
  match P v with
  | .source => False
  | .pass p _ _ => u = p
  | .mix p q _ _ _ _ _ => u = p ∨ u = q

def dagRoute {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (v : Fin N) : Route (Fin N) :=
  match P v with
  | .source => .source v
  | .pass p _ len => .pass len (dagRoute P p)
  | .mix p q _ _ lenP lenQ gamma =>
      .mix gamma (.pass lenP (dagRoute P p)) (.pass lenQ (dagRoute P q))
termination_by v.val
decreasing_by assumption

noncomputable def routeAtom {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (v : Fin N) (t : ℕ → ℝ) (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (s : (dagRoute P v).sites) : Atom :=
  physicalAtom t (edge s.val) ((dagRoute P v).mass s.val) (z s.val)

def routePrefix (w : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, w i

def prefixDistribution (w : ℕ → ℝ) (m i : ℕ) : ℝ :=
  if i < m then w i / routePrefix w m else 0

def ladderEpsilon (k : ℕ) (c : ℝ) : ℝ := c / (k + 1 : ℕ)

def ladderHeight (k : ℕ) (c : ℝ) (v : ℕ) : ℝ :=
  if v < k then 0 else ladderEpsilon k c * (v - k + 2 : ℕ)

def ladderProgram (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (v : Fin (2 * k)) : RankedStep v :=
  if hsrc : v.val < k then .source
  else if hhyb : v.val + 1 < 2 * k then
    let p : Fin (2 * k) := ⟨if v.val = k then 0 else v.val - 1, by
      split_ifs <;> have := v.isLt <;> omega⟩
    let q : Fin (2 * k) := ⟨v.val - k + 1, by have := v.isLt; omega⟩
    .mix p q (by dsimp [p]; split_ifs <;> omega) (by dsimp [q]; omega)
      (ladderHeight k c v.val - ladderHeight k c p.val)
      (ladderHeight k c v.val - ladderHeight k c q.val)
      (routePrefix w q.val / routePrefix w (q.val + 1))
  else
    let p : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
    .pass p (by have := v.isLt; dsimp [p]; omega)
      (ladderHeight k c v.val - ladderHeight k c p.val)

def stepMean {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (M : Fin N → ℝ) (v : Fin N) : ℝ :=
  match P v with
  | .source => 0
  | .pass p _ len => len + M p
  | .mix p q _ _ lenP lenQ gamma => gamma * (lenP + M p) + (1 - gamma) * (lenQ + M q)

def stepMass {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (F : Fin N → ℝ) (s v : Fin N) : ℝ :=
  match P v with
  | .source => if s = v then 1 else 0
  | .pass p _ _ => F p
  | .mix p q _ _ _ _ gamma => gamma * F p + (1 - gamma) * F q

def ladderDistribution (k : ℕ) (w : ℕ → ℝ) (v i : ℕ) : ℝ :=
  if v < k then (if i = v then 1 else 0)
  else if v + 1 < 2 * k then prefixDistribution w (v - k + 2) i
  else prefixDistribution w k i

def ladderSink (k : ℕ) (hk : 0 < k) : Fin (2 * k) := ⟨2 * k - 1, by omega⟩

/-- The literal ranked ladder has the prescribed independent-parent source
law and the same total off-backbone length c on average. Each edge length is
a strict positive difference of a node potential; therefore every complete
source-to-sink route in fact has total length c. -/

def Route.AllLengths {ι : Type*} : Route ι → ℝ → Prop
  | .source _, c => c = 0
  | .pass len r, c => r.AllLengths (c - len)
  | .mix _ r s, c => r.AllLengths c ∧ s.AllLengths c

def stepLengths {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (H : Fin N → ℝ) (v : Fin N) : Prop :=
  match P v with
  | .source => H v = 0
  | .pass p _ len => H v - len = H p
  | .mix p q _ _ lenP lenQ _ => H v - lenP = H p ∧ H v - lenQ = H q

structure NetworkWitness (n : ℕ) (t f : ℕ → ℝ) (r : ℕ) where
  size : ℕ
  program : ∀ v : Fin size, RankedStep v
  role : Fin size → VertexRole
  sink : Fin size
  sourceEdge : Fin size → ℕ
  sourcePoint : Fin size → ℝ
  valid : ∀ v, (program v).Valid
  binary : BinaryDegrees (dagArc program) role
  source_role : ∀ v, role v = .source ↔ dagSource program v
  sink_role : role sink = .sink
  unique_sink : roleCount role .sink = 1
  reticulations : roleCount role .hybrid = r
  source_bound : ∀ v, dagSource program v → sourceEdge v < n
  source_left : ∀ v, dagSource program v → t (sourceEdge v) < sourcePoint v
  source_right : ∀ v, dagSource program v → sourcePoint v < t (sourceEdge v + 1)
  source_injective : ∀ u v, dagSource program u → dagSource program v →
    sourcePoint u = sourcePoint v → u = v
  observation : ∀ j ≤ n, (dagRoute program sink).distance sourcePoint (t j) = f j

def NetworkRealizes (n : ℕ) (t f : ℕ → ℝ) (r : ℕ) : Prop :=
  Nonempty (NetworkWitness n t f r)

def networkProfile {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (v : Fin N) (t : ℕ → ℝ) (z : Fin N → ℝ) : ℕ → ℝ :=
  fun j => (dagRoute P v).distance z (t j)

def NetworkWitness.reprofile {n r : ℕ} {t f : ℕ → ℝ}
    (W : NetworkWitness n t f r) (g : ℕ → ℝ)
    (h : ∀ j ≤ n, f j = g j) : NetworkWitness n t g r where
  size := W.size
  program := W.program
  role := W.role
  sink := W.sink
  sourceEdge := W.sourceEdge
  sourcePoint := W.sourcePoint
  valid := W.valid
  binary := W.binary
  source_role := W.source_role
  sink_role := W.sink_role
  unique_sink := W.unique_sink
  reticulations := W.reticulations
  source_bound := W.source_bound
  source_left := W.source_left
  source_right := W.source_right
  source_injective := W.source_injective
  observation := fun j hj => (W.observation j hj).trans (h j hj)

end PathAttachment

namespace PathAttachmentChallenge

open PathAttachment

theorem atom_physical_distance (t : ℕ → ℝ) (ht : StrictMono t)
    (a : Atom) (ha : a.Positive) (j : ℕ) :
    a.weight * |a.point t - t j| = a.potential t j := by
  sorry

theorem physicalAtom_spec (t : ℕ → ℝ) (e : ℕ) (w z : ℝ)
    (hw : 0 < w) (hz₀ : t e < z) (hz₁ : z < t (e + 1)) :
    (physicalAtom t e w z).Positive ∧
      (physicalAtom t e w z).weight = w ∧
      (physicalAtom t e w z).point t = z := by
  sorry

theorem same_profile_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (t : ℕ → ℝ) (ht : StrictMono t)
    (n : ℕ) (hn : 0 < n) (c d : ℝ) (A : ι → Atom) (B : κ → Atom)
    (hA : ∀ i, (A i).edge < n) (hB : ∀ i, (B i).edge < n)
    (hwA : weight A = 1) (hwB : weight B = 1) :
    (∀ j ≤ n, profile t c A j = profile t d B j) ↔
      c = d ∧ ∀ j ≤ n, mass A j = mass B j := by
  sorry

theorem recover_decode {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (hA : ∀ i, (A i).edge < n) (hw : weight A = 1) :
    ∀ j, mass A j = decode n t (profile t c A) j := by
  sorry

theorem reconstruct_profile {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t f : ℕ → ℝ) (ht : StrictMono t)
    (A : ι → Atom) (hA : ∀ i, (A i).edge < n)
    (hm : ∀ j, mass A j = decode n t f j) :
    weight A = 1 ∧ ∀ j ≤ n, profile t (decodedStem n t f) A j = f j := by
  sorry

theorem raw_profile_realization (n : ℕ) (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (hp : ∀ j, 0 ≤ decode n t f j) (hi : NoIsolated (decode n t f)) :
    let C := positiveEdges n (decode n t f)
    Valid n (coverAtom (decode n t f) C) ∧
    weight (coverAtom (decode n t f) C) = 1 ∧
    ∀ j ≤ n, profile t (decodedStem n t f) (coverAtom (decode n t f) C) j = f j := by
  sorry

theorem raw_profile_necessity {ι : Type*} [Fintype ι]
    (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (ht : StrictMono t)
    (c : ℝ) (A : ι → Atom) (ha : Valid n A) (hw : weight A = 1) :
    (∀ j, 0 ≤ decode n t (profile t c A) j) ∧
    NoIsolated (decode n t (profile t c A)) ∧
    decodedStem n t (profile t c A) = c := by
  sorry

theorem run_minimum_sites {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) :
    Valid n (coverAtom p R.edges) ∧
    (∀ j, mass (coverAtom p R.edges) j = p j) ∧
    Fintype.card R.edges = R.cost ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom),
      (∀ i, (A i).Positive) → (∀ j, mass A j = p j) → R.cost ≤ Fintype.card ι := by
  sorry

theorem singleton_run_obstruction {ι : Type*} [Fintype ι] {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (i : Fin b) (hi : R.length i = 1) :
    ¬ ∃ (A : ι → Atom),
      (∀ a, (A a).Positive) ∧ ∀ j, mass A j = p j := by
  sorry

theorem cover_sites_injective (p : ℕ → ℝ) (C : Finset ℕ) (hc : Covers p C)
    (t : ℕ → ℝ) (ht : StrictMono t) :
    Function.Injective (fun i : C => (coverAtom p C i).point t) := by
  sorry

theorem refined_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Atom) (i : ι) (m : ℕ) (hm : 0 < m) (j : ℕ) :
    mass (refinedAtoms A i m) j = mass A j := by
  sorry

theorem refined_card {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (m : ℕ) :
    Fintype.card (RefinedIndex i m) = Fintype.card ι - 1 + m := by
  sorry

theorem refined_sites_injective {ι : Type*} (A : ι → Atom)
    (hA : ∀ j, (A j).Positive) (he : Function.Injective (fun j => (A j).edge))
    (i : ι) (m : ℕ) (hm : 0 < m) (t : ℕ → ℝ) (ht : StrictMono t) :
    Function.Injective (fun j : RefinedIndex i m => (refinedAtoms A i m j).point t) := by
  sorry

theorem refined_same_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (t : ℕ → ℝ) (c : ℝ) (A : ι → Atom)
    (hA : Valid n A) (i : ι) (m : ℕ) (hm : 0 < m) :
    ∀ j, profile t c (refinedAtoms A i m) j = profile t c A j := by
  sorry

theorem uniform_minimum_sites (L : ℕ) (hL : 2 ≤ L) :
    let R := uniformRun L (by omega)
    Valid (L - 1) (coverAtom (uniformMass L) R.edges) ∧
    weight (coverAtom (uniformMass L) R.edges) = 1 ∧
    (∀ j, mass (coverAtom (uniformMass L) R.edges) j = uniformMass L j) ∧
    Fintype.card R.edges = (L + 1) / 2 ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom),
      (∀ i, (A i).Positive) → (∀ j, mass A j = uniformMass L j) →
        (L + 1) / 2 ≤ Fintype.card ι := by
  sorry

theorem arbitrarily_large_site_minimum (r : ℕ) :
    (uniformRun (2 * r + 2) (by omega)).cost = r + 1 := by
  sorry

theorem binary_degree_count {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole)
    (h : BinaryDegrees arc role) :
    roleCount role .hybrid + roleCount role .sink =
      roleCount role .source + roleCount role .branch := by
  sorry

theorem one_sink_reticulation_count {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole)
    (h : BinaryDegrees arc role) (hone : roleCount role .sink = 1)
    (hsource : 0 < roleCount role .source) :
    roleCount role .hybrid = roleCount role .source - 1 +
      roleCount role .branch := by
  sorry

theorem ladder_binary_degrees (k : ℕ) (hk : 0 < k) :
    BinaryDegrees (ladderArc k) (ladderRole k) := by
  sorry

theorem dag_attachment_law {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (hP : ∀ v, (P v).Valid) (v : Fin N)
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ)
    (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1)) :
    Valid n (routeAtom P v t edge z) ∧
      weight (routeAtom P v t edge z) = 1 ∧
      ∀ j, profile t (dagRoute P v).meanLength (routeAtom P v t edge z) j =
        (dagRoute P v).distance z (t j) := by
  sorry

theorem graph_reticulation_lower_for_route {N : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v)
    (hdegree : BinaryDegrees (dagArc P) role) (hsink : roleCount role .sink = 1)
    (v : Fin N) :
    (dagRoute P v).sites.card - 1 ≤ roleCount role .hybrid := by
  sorry

theorem network_profile_necessary_conditions {N : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (hP : ∀ v, (P v).Valid)
    (v : Fin N) (hv : ¬ dagSource P v) (t : ℕ → ℝ) (ht : StrictMono t)
    (n : ℕ) (hn : 0 < n) (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1)) :
    (∀ j, 0 ≤ decode n t (networkProfile P v t z) j) ∧
    NoIsolated (decode n t (networkProfile P v t z)) ∧
    0 < decodedStem n t (networkProfile P v t z) := by
  sorry

theorem network_reticulation_minimum_lower {N b n : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (hP : ∀ v, (P v).Valid)
    (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v)
    (hdegree : BinaryDegrees (dagArc P) role) (hsink : roleCount role .sink = 1)
    (v : Fin N) (t : ℕ → ℝ) (ht : StrictMono t) (hn : 0 < n)
    (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1))
    (R : RunSystem b n (decode n t (networkProfile P v t z)))
    (hrun : ∀ i, 2 ≤ R.length i) :
    R.cost - 1 ≤ roleCount role .hybrid := by
  sorry

theorem dag_route_mean_pos {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (hP : ∀ v, (P v).Valid) (v : Fin N) (hv : ¬ dagSource P v) :
    0 < (dagRoute P v).meanLength := by
  sorry

theorem dag_route_source_bound {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v) (v : Fin N) :
    (dagRoute P v).sites.card ≤ roleCount role .source := by
  sorry

theorem weighted_ladder_realization (k : ℕ) (hk : 0 < k)
    (w : ℕ → ℝ) (c : ℝ) (hw : ∀ i < k, 0 < w i)
    (htotal : routePrefix w k = 1) (hc : 0 < c) :
    (∀ v, (ladderProgram k hk w c v).Valid) ∧
    BinaryDegrees (dagArc (ladderProgram k hk w c)) (ladderRole k) ∧
    roleCount (ladderRole k) .source = k ∧
    roleCount (ladderRole k) .hybrid = k - 1 ∧
    roleCount (ladderRole k) .sink = 1 ∧
    (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).meanLength = c ∧
    ∀ s, (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).mass s =
      if s.val < k then w s.val else 0 := by
  sorry

theorem weighted_ladder_constant_length (k : ℕ) (hk : 0 < k)
    (w : ℕ → ℝ) (c : ℝ) :
    (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).AllLengths c := by
  sorry

theorem atom_ladder_realizes {ι : Type*} [Fintype ι]
    (n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (c : ℝ) (hc : 0 < c)
    (A : ι → Atom) (hA : Valid n A) (hweight : weight A = 1)
    (hinj : Function.Injective (fun i => (A i).point t)) :
    NetworkRealizes n t (profile t c A) (Fintype.card ι - 1) := by
  sorry

theorem refined_optimal_law {b n : ℕ} (hn : 0 < n) (t f : ℕ → ℝ)
    (ht : StrictMono t) (R : RunSystem b n (decode n t f))
    (hr : ∀ i, 2 ≤ R.length i) (i : R.edges) (m : ℕ) (hm : 0 < m) :
    let A := coverAtom (decode n t f) R.edges
    Valid n (refinedAtoms A i m) ∧
    weight (refinedAtoms A i m) = 1 ∧
    Function.Injective (fun j => (refinedAtoms A i m j).point t) ∧
    (∀ j ≤ n, profile t (decodedStem n t f) (refinedAtoms A i m) j = f j) ∧
    Fintype.card (RefinedIndex i m) = R.cost - 1 + m := by
  sorry

theorem network_feasibility_iff (n : ℕ) (hn : 0 < n) (t f : ℕ → ℝ)
    (ht : StrictMono t) :
    (∃ r, NetworkRealizes n t f r) ↔
      (∀ j, 0 ≤ decode n t f j) ∧ NoIsolated (decode n t f) ∧
        0 < decodedStem n t f := by
  sorry

theorem network_witness_minimum_lower {b n r : ℕ} (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (R : RunSystem b n (decode n t f)) (hr : ∀ i, 2 ≤ R.length i)
    (W : NetworkWitness n t f r) : R.cost - 1 ≤ r := by
  sorry

theorem network_reticulation_spectrum {b n : ℕ} (hn : 0 < n)
    (t f : ℕ → ℝ) (ht : StrictMono t)
    (R : RunSystem b n (decode n t f)) (hr : ∀ i, 2 ≤ R.length i)
    (hc : 0 < decodedStem n t f) (r : ℕ) :
    NetworkRealizes n t f r ↔ R.cost - 1 ≤ r := by
  sorry

end PathAttachmentChallenge
