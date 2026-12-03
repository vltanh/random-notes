module

public import Mathlib

@[expose] public section

open scoped BigOperators

attribute [local instance] Classical.propDecidable

noncomputable section

namespace CamusQuartetStopChallenge

abbrev Resolution := Fin 3

def isLaw {Ω : Type*} [Fintype Ω] (law : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ law x) ∧ (∑ x, law x) = 1

def mscMass (length : ℝ) (display observed : Resolution) : ℝ :=
  Real.exp (-length) / 3 + if display = observed then 1 - Real.exp (-length) else 0

def mixture {State : Type*} [Fintype State]
    (w : State → ℝ) (length : State → ℝ) (display : State → Resolution)
    (q : Resolution) : ℝ :=
  ∑ s, w s * mscMass (length s) (display s) q

def excess (p : Resolution → ℝ) (q : Resolution) : ℝ :=
  max (p q - p 0) (max (p q - p 1) (p q - p 2))

def empiricalMass {A : Type*} {ℓ : ℕ}
    (observations : Fin ℓ → A → Resolution) (a : A) (q : Resolution) : ℝ :=
  ((Finset.univ.filter (fun j => observations j a = q)).card : ℝ) / ℓ

def certifies {A : Type*} {ℓ : ℕ}
    (observations : Fin ℓ → A → Resolution) (τ : ℝ) (a : A) (q : Resolution) : Prop :=
  τ < excess (empiricalMass observations a) q

def simultaneousFailure {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ)
    (truth : A → Resolution → ℝ) (ε η : ℝ) : ℝ :=
  ∑ sample : Fin ℓ → A → Resolution,
    if ∃ a q,
        (certifies sample (ε + 2 * η) a q ∧ excess (truth a) q = 0) ∨
        (2 * ε + 4 * η < excess (truth a) q ∧
          ¬ certifies sample (ε + 2 * η) a q)
    then ∏ j, law j (sample j)
    else 0

def countGapMean {A : Type*} [Fintype A]
    (law : (A → Resolution) → ℝ) (a : A) (q r : Resolution) : ℝ :=
  ∑ x : A → Resolution,
    law x * ((if x a = q then (1 : ℝ) else 0) - (if x a = r then 1 else 0))

def gainUnion {E Q : Type*} [DecidableEq Q]
    (gain : E → Finset Q) (F : Finset E) : Finset Q := F.biUnion gain

def covers {E Q : Type*} [DecidableEq Q]
    (gain : E → Finset Q) (F : Finset E) (R : Finset Q) : Prop :=
  R ⊆ gainUnion gain F

def coverBudget {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (R : Finset Q) : WithTop ℕ :=
  (edges.powerset.filter (fun F => compatible F ∧ covers gain F R)).inf
    (fun F => (F.card : WithTop ℕ))

def scoreAt {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (R : Finset Q) (k : ℕ) : ℕ :=
  ((Finset.range (k+1)).biUnion fun j => edges.powersetCard j).sup
    (fun F => if compatible F then (gainUnion gain F ∩ R).card else 0)

def support {E Q : Type*} [DecidableEq Q]
    (edges : Finset E) (gain : E → Finset Q) (q : Q) : Finset E :=
  edges.filter (fun e => q ∈ gain e)

def laminar {Taxon : Type*} [DecidableEq Taxon] (family : Set (Finset Taxon)) : Prop :=
  ∀ B ∈ family, ∀ C ∈ family, Disjoint B C ∨ B ⊆ C ∨ C ⊆ B

/-- Caterpillar leaves 0 through 7 are a through h. Internal vertices
8 through 14 represent the successive nested clades. Vertex 15 is
reserved for the donor branch subdivision in the switched tree. -/
def caterpillarParent (i : Fin 16) : Option (Fin 16) :=
  if i.val < 2 then some 8
  else if i.val < 8 then some (Fin.ofNat 16 (i.val + 7))
  else if i.val < 14 then some (i + 1)
  else none

def pathUp (parent : Fin 16 → Option (Fin 16)) : ℕ → Fin 16 → Finset (Fin 16)
  | 0, i => {i}
  | n+1, i =>
    match parent i with
    | none => {i}
    | some j => insert i (pathUp parent n j)

def oldPath (i : Fin 16) : Finset (Fin 16) := pathUp caterpillarParent 16 i

abbrev Addition := Fin 16 × Fin 16

def legal (e : Addition) : Prop :=
  e.1.val < 14 ∧ e.2.val < 14 ∧ e.2 ∉ oldPath e.1

def switchedParent (e : Addition) (i : Fin 16) : Option (Fin 16) :=
  if i = e.1 ∨ i = e.2 then some 15
  else if i = 15 then caterpillarParent e.1
  else caterpillarParent i

def treeDistance (parent : Fin 16 → Option (Fin 16)) (a b : Fin 16) : ℕ :=
  ((pathUp parent 16 a) \ (pathUp parent 16 b)).card +
    ((pathUp parent 16 b) \ (pathUp parent 16 a)).card

structure Split where
  a : Fin 16
  b : Fin 16
  c : Fin 16
  d : Fin 16
  deriving DecidableEq

def displayed (parent : Fin 16 → Option (Fin 16)) (q : Split) : Prop :=
  let d := treeDistance parent
  d q.a q.b + d q.c q.d < min (d q.a q.c + d q.b q.d) (d q.a q.d + d q.b q.c)

def targets : Finset Split :=
  {⟨0, 3, 1, 2⟩, ⟨1, 7, 2, 5⟩, ⟨1, 7, 5, 6⟩, ⟨2, 4, 3, 5⟩}

def plateauGain (e : Addition) : Finset Split :=
  targets.filter (fun q => displayed (switchedParent e) q ∧ ¬ displayed caterpillarParent q)

def plateauEdges : Finset Addition :=
  Finset.univ.filter (fun e => legal e ∧ (plateauGain e).Nonempty)

def cyclePath (e : Addition) : Finset (Fin 16) :=
  let a := oldPath ((caterpillarParent e.1).getD 14)
  let b := oldPath ((caterpillarParent e.2).getD 14)
  let lca := (a ∩ b).min
  (a \ b) ∪ (b \ a) ∪ (Finset.univ.filter (fun u => (u : WithTop (Fin 16)) = lca))

def plateauCompatible (F : Finset Addition) : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint (cyclePath e) (cyclePath f)

def survivalMixture (λ x y : ℝ) : ℝ :=
  (1 - λ) * Real.exp (-x) + λ * Real.exp (-(x+y))

def stemLaw {Ω : Type*} (joined separate : Ω → ℝ) (survival : ℝ) (ω : Ω) : ℝ :=
  (1 - survival) * joined ω + survival * separate ω

def totalVariation {Ω : Type*} [Fintype Ω] (p r : Ω → ℝ) : ℝ :=
  (∑ x, |p x - r x|) / 2

def productLaw {Ω : Type*} (ℓ : ℕ) (p : Ω → ℝ) (sample : Fin ℓ → Ω) : ℝ :=
  ∏ j, p (sample j)

theorem msc_excess
    {State : Type*} [Fintype State] (w length : State → ℝ)
    (display : State → Resolution) (hw : isLaw w)
    (hpos : ∀ s, 0 < w s ∧ 0 < length s)
    (hmissing : ∃ q : Resolution, ∀ s, display s ≠ q) (q : Resolution) :
    excess (mixture w length display) q =
      ∑ s, w s * (if display s = q then 1 - Real.exp (-length s) else 0) ∧
    (0 < excess (mixture w length display) q ↔ ∃ s, display s = q) := by
  sorry

theorem simultaneous_filter
    {A : Type*} [Fintype A] {ℓ : ℕ}
    (law : Fin ℓ → (A → Resolution) → ℝ) (truth : A → Resolution → ℝ)
    (hlaw : ∀ j, isLaw (law j)) (htruth : ∀ a, isLaw (truth a)) (hℓ : 0 < ℓ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η)
    (herror : ∀ j a q r,
      |countGapMean (law j) a q r - (truth a q - truth a r)| ≤ 2 * η) :
    simultaneousFailure law truth ε η ≤
      6 * (Fintype.card A : ℝ) * Real.exp (-(ℓ : ℝ) * ε^2 / 2) := by
  sorry

theorem lower_bound_and_saturation
    {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified trueGain : Finset Q)
    (hsub : certified ⊆ trueGain) (F : Finset E)
    (hF : F ⊆ edges) (hcompatible : compatible F) (hcovers : covers gain F trueGain) :
    coverBudget edges compatible gain certified ≤ coverBudget edges compatible gain trueGain ∧
    coverBudget edges compatible gain trueGain ≤ F.card ∧
    (∀ k : ℕ, coverBudget edges compatible gain certified ≤ k ↔
      scoreAt edges compatible gain certified k = certified.card) := by
  sorry

theorem packing_lower_bound
    {E Q : Type*} [DecidableEq E] [DecidableEq Q]
    (edges : Finset E) (compatible : Finset E → Prop) [DecidablePred compatible]
    (gain : E → Finset Q) (certified witness : Finset Q) (hw : witness ⊆ certified)
    (hdisjoint : ∀ q ∈ witness, ∀ r ∈ witness, q ≠ r →
      Disjoint (support edges gain q) (support edges gain r)) :
    (witness.card : WithTop ℕ) ≤ coverBudget edges compatible gain certified := by
  sorry

theorem clade_witness_separation
    {Taxon E Q : Type*} [DecidableEq Taxon] [DecidableEq Q]
    (edges : Finset E) (gain : E → Finset Q)
    (clade : Q → Finset Taxon) (recipient : E → Finset Taxon)
    (tips : Q → Finset Taxon) (family : Set (Finset Taxon))
    (hlaminar : laminar family)
    (hclade : ∀ q, clade q ∈ family ∧ tips q ⊆ clade q)
    (hrecipient : ∀ e, recipient e ∈ family)
    (hchanged : ∀ e q, q ∈ gain e → ¬ Disjoint (recipient e) (tips q) ∧
      ¬ tips q ⊆ recipient e)
    (q r : Q) (hdisjoint : Disjoint (clade q) (clade r)) :
    Disjoint (support edges gain q) (support edges gain r) := by
  sorry

theorem caterpillar_plateau :
    scoreAt plateauEdges plateauCompatible plateauGain targets 0 = 0 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 1 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 2 = 2 ∧
    scoreAt plateauEdges plateauCompatible plateauGain targets 3 = 3 := by
  sorry

theorem hidden_gall
    {Ω : Type*} (joined separate : Ω → ℝ)
    (λ x y : ℝ) (hλ : 0 < λ ∧ λ < 1) (hx : 0 < x) (hy : 0 < y) :
    ∃ stem : ℝ, 0 < stem ∧
      ∀ ω, (1 - λ) * stemLaw joined separate (Real.exp (-x)) ω +
            λ * stemLaw joined separate (Real.exp (-(x+y))) ω =
          stemLaw joined separate (Real.exp (-stem)) ω := by
  sorry

theorem rare_reticulation
    {Ω : Type*} [Fintype Ω] (base altered : Ω → ℝ)
    (hbase : isLaw base) (halt : isLaw altered) (λ : ℝ)
    (hλ : 0 ≤ λ ∧ λ ≤ 1) (ℓ : ℕ) :
    totalVariation
      (productLaw ℓ (fun ω => (1-λ) * base ω + λ * altered ω))
      (productLaw ℓ base) ≤ 1 - (1 - λ)^ℓ := by
  sorry

end CamusQuartetStopChallenge
