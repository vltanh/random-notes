module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace LocusQuartets

inductive GeneTree where
  | tip : ℕ → GeneTree
  | join : GeneTree → GeneTree → GeneTree
  deriving DecidableEq

inductive TaggedTree where
  | tip : Fin 4 → TaggedTree
  | join : Bool → GeneTree → TaggedTree → TaggedTree → TaggedTree
  deriving DecidableEq

inductive Split where
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq

def tips : GeneTree → List ℕ
  | .tip a => [a]
  | .join l r => tips l ++ tips r

def speciesSet (species : ℕ → Fin 4) : GeneTree → Finset (Fin 4)
  | .tip i => {species i}
  | .join l r => speciesSet species l ∪ speciesSet species r

def restrict (species : ℕ → Fin 4) (marked : Finset ℕ) :
    GeneTree → Finset (Fin 4) × Option TaggedTree
  | .tip i =>
      ({species i}, if i ∈ marked then some (.tip (species i)) else none)
  | .join left right =>
      let (L, T) := restrict species marked left
      let (R, U) := restrict species marked right
      let restricted := match T,U with
      | some t, some u => some (.join (decide ((L ∩ R).Nonempty)) (.join left right) t u)
      | none, t => t
      | t, none => t
      (L ∪ R, restricted)

def cherry : TaggedTree → Option (Fin 4 × Fin 4)
  | .tip _ => none
  | .join _ _ (.tip a) (.tip b) => some (a,b)
  | .join _ _ left right => (cherry left).orElse (fun _ => cherry right)

def asSplit (a b : Fin 4) : Split :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
     (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then .ab_cd
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
     (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then .ac_bd
  else .ad_bc

/-- The anchor LCA of a balanced quartet is its root; for a pectinate
quartet it is the root of the ingroup triple. -/
def accepted : TaggedTree → Option (GeneTree × Split)
  | .tip _ => none
  | .join true _ _ _ => none
  | .join false _ (.tip _) (.join true _ _ _) => none
  | .join false _ (.join true _ _ _) (.tip _) => none
  | tree@(.join false _ (.tip _) (.join false inner _ _)) =>
      (cherry tree).map (fun (a,b) => (inner, asSplit a b))
  | tree@(.join false _ (.join false inner _ _) (.tip _)) =>
      (cherry tree).map (fun (a,b) => (inner, asSplit a b))
  | tree@(.join false root _ _) =>
      (cherry tree).map (fun (a,b) => (root, asSplit a b))

def forestPairs (size : ℕ) : List (ℕ × ℕ) :=
  (List.range size).flatMap (fun i =>
    ((List.range size).filter (fun j => i < j)).map (fun j => (i,j)))

def mergeForest (forest : List GeneTree) (i j : ℕ) : List GeneTree :=
  match forest[i]?, forest[j]? with
  | some a, some b =>
    ((forest.zipIdx.filter (fun entry => entry.2 ≠ i ∧ entry.2 ≠ j)).map Prod.fst) ++
      [.join a b]
  | _, _ => forest

def rankedHistories : ℕ → List GeneTree → List GeneTree
  | 0, [tree] => [tree]
  | 0, _ => []
  | steps+1, forest =>
      (forestPairs forest.length).flatMap (fun (i,j) =>
        rankedHistories steps (mergeForest forest i j))

def leafChoices (species : ℕ → Fin 4) (g : GeneTree) : Finset (Finset ℕ) :=
  ((tips g).toFinset.powersetCard 4).filter (fun m => (m.image species).card = 4)

noncomputable def groupedScore (species : ℕ → Fin 4) (g : GeneTree) (s : Split) : ℕ :=
  ((leafChoices species g).toList.filterMap (fun marked =>
      (((restrict species marked g).2).bind accepted).bind (fun (w,t) =>
        if t = s then some w else none))).eraseDups.length

noncomputable def voteFromPair (A : Finset (Fin 4)) : Option Split :=
  match A.toList with
  | [a,b] => some (asSplit a b)
  | _ => none

noncomputable def anchorVotes (species : ℕ → Fin 4) (outside : Finset (Fin 4)) :
    GeneTree → List Split
  | .tip _ => []
  | .join left right =>
      let L := speciesSet species left
      let R := speciesSet species right
      let isSpec := decide (L ∩ R = ∅)
      let current :=
        if isSpec && L.card == 2 && (R.card == 2 || (R.card == 1 && outside.card == 1))
        then (voteFromPair L).toList
        else if isSpec && R.card == 2 && L.card == 1 && outside.card == 1
        then (voteFromPair R).toList
        else []
      current ++ anchorVotes species (if isSpec then outside ∪ R else outside) left ++
        anchorVotes species (if isSpec then outside ∪ L else outside) right

def twoTwoSpecies (i : ℕ) : Fin 4 :=
  if i < 2 then 0 else if i < 4 then 1 else if i = 4 then 2 else 3

def twoTwoHistories : List GeneTree :=
  rankedHistories 5 ((List.range 6).map GeneTree.tip)

noncomputable def twoTwoTotal (s : Split) : ℕ :=
  (twoTwoHistories.map (fun g => groupedScore twoTwoSpecies g s)).sum

noncomputable def separation (λ c : ℝ) : ℝ :=
  λ * Real.exp (-2*λ) * (∫ x in (0 : ℝ)..1, Real.exp ((λ - c)*x))

noncomputable def classContrast (λ : ℝ) : ℝ :=
  (8/675) * Real.exp (-2*λ) * (separation λ 1 - separation λ 2)^2

/-- Expectations connected by the DLCoal couplings in the manuscript. -/
structure CoupledMeans (λ ε μ : ℝ) where
  noInternalBirth : ℝ
  truncatedReference : ℝ
  conditionalResolved : ℝ
  pureBirthResolved : ℝ
  withLossResolved : ℝ
  noBirthMass : noInternalBirth = Real.exp (-2*λ*ε)
  truncatedFormula : truncatedReference = classContrast λ
  conditionalBound :
    truncatedReference - 120*ε - 121*λ^3 ≤ conditionalResolved
  internalBirthBound :
    noInternalBirth * conditionalResolved - 22*λ*ε ≤ pureBirthResolved
  lossBound : pureBirthResolved - 8192*μ ≤ withLossResolved

end LocusQuartets

namespace LocusQuartetsChallenge

open LocusQuartets

theorem disjoint_exterior_anchor_score (g : GeneTree) (h : (tips g).Nodup)
    (species : ℕ → Fin 4) (s : Split) :
    ((anchorVotes species ∅ g).filter (fun x => x = s)).length =
      groupedScore species g s := by
  sorry

theorem six_lineage_class_totals :
    twoTwoHistories.length = 2700 ∧
    twoTwoTotal Split.ab_cd = 452 ∧
    twoTwoTotal Split.ac_bd = 420 ∧
    twoTwoTotal Split.ad_bc = 420 := by
  sorry

theorem group_advantage :
    ((twoTwoTotal Split.ab_cd : ℚ) - twoTwoTotal Split.ac_bd) /
      twoTwoHistories.length = 8/675 := by
  sorry

theorem reference_class_lower (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7) :
    λ^2 / 10800 < classContrast λ := by
  sorry

theorem positive_loss_class_gap (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7)
    (m : CoupledMeans λ (λ^3) (λ^4)) :
    λ^2 / 30000 < m.withLossResolved := by
  sorry

theorem eventual_discordant_preference (scoreGap : ℕ → ℝ) (g : ℝ) (positive : 0 < g)
    (converges : Filter.Tendsto scoreGap Filter.atTop (nhds g)) :
    ∀ᶠ n in Filter.atTop, 0 < scoreGap n := by
  sorry

end LocusQuartetsChallenge
