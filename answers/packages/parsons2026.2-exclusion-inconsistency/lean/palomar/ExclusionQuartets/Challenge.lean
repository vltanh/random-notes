module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace ExclusionQuartets

inductive GeneTree where
  | tip : ℕ → GeneTree
  | join : GeneTree → GeneTree → GeneTree
  deriving DecidableEq

inductive TaggedTree where
  | tip : Fin 4 → TaggedTree
  | join : Bool → TaggedTree → TaggedTree → TaggedTree
  deriving DecidableEq

inductive Split where
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq

def restrict (species : ℕ → Fin 4) (marked : Finset ℕ) :
    GeneTree → Finset (Fin 4) × Option TaggedTree
  | .tip i =>
      ({species i}, if i ∈ marked then some (.tip (species i)) else none)
  | .join left right =>
      let (L, T) := restrict species marked left
      let (R, U) := restrict species marked right
      let restricted := match T,U with
      | some t, some u => some (.join (decide ((L ∩ R).Nonempty)) t u)
      | none, t => t
      | t, none => t
      (L ∪ R, restricted)

def cherry : TaggedTree → Option (Fin 4 × Fin 4)
  | .tip _ => none
  | .join _ (.tip a) (.tip b) => some (a,b)
  | .join _ left right => (cherry left).orElse (fun _ => cherry right)

def asSplit (a b : Fin 4) : Split :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
     (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then .ab_cd
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
     (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then .ac_bd
  else .ad_bc

def accepted : TaggedTree → Option Split
  | .tip _ => none
  | .join true _ _ => none
  | .join false (.tip _) (.join true _ _) => none
  | .join false (.join true _ _) (.tip _) => none
  | tree => (cherry tree).map (fun (a,b) => asSplit a b)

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

def scored (species : ℕ → Fin 4) (marked : Finset ℕ) (tree : GeneTree) : Option Split :=
  ((restrict species marked tree).2).bind accepted

def twoTwoSpecies (i : ℕ) : Fin 4 :=
  if i < 2 then 0 else if i < 4 then 1 else if i = 4 then 2 else 3

def twoTwoHistories : List GeneTree :=
  rankedHistories 5 ((List.range 6).map GeneTree.tip)

def twoTwoScore (s : Option Split) : ℕ :=
  (twoTwoHistories.filter (fun g => scored twoTwoSpecies {0,2,4,5} g = s)).length

noncomputable def separation (λ c : ℝ) : ℝ :=
  λ * Real.exp (-2*λ) * (∫ x in (0 : ℝ)..1, Real.exp ((λ - c)*x))

noncomputable def starContrast (λ : ℝ) : ℝ :=
  (2/45) * Real.exp (-2*λ) * (separation λ 1 - separation λ 2)^2

/-- Expectations connected by the DLCoal couplings proved in the manuscript. -/
structure CoupledMeans (λ ε μ : ℝ) where
  noInternalBirth : ℝ
  truncatedReference : ℝ
  conditionalResolved : ℝ
  pureBirthResolved : ℝ
  withLossResolved : ℝ
  noBirthMass : noInternalBirth = Real.exp (-2*λ*ε)
  truncatedFormula : truncatedReference = starContrast λ
  conditionalBound :
    truncatedReference - 120*ε - 121*λ^3 ≤ conditionalResolved
  internalBirthBound :
    noInternalBirth * conditionalResolved - 22*λ*ε ≤ pureBirthResolved
  lossBound : pureBirthResolved - 8192*μ ≤ withLossResolved

end ExclusionQuartets

namespace ExclusionQuartetsChallenge

open ExclusionQuartets

theorem six_lineage_counts :
    twoTwoHistories.length = 2700 ∧
    twoTwoScore (some Split.ab_cd) = 236 ∧
    twoTwoScore (some Split.ac_bd) = 206 ∧
    twoTwoScore (some Split.ad_bc) = 206 ∧
    twoTwoScore none = 2052 := by
  sorry

theorem fixed_tuple_grouping_excess :
    (twoTwoScore (some Split.ab_cd) : ℚ) / twoTwoHistories.length -
      (twoTwoScore (some Split.ac_bd) : ℚ) / twoTwoHistories.length = 1/90 := by
  sorry

theorem reference_lower_bound (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7) :
    λ^2 / 2880 < starContrast λ := by
  sorry

theorem positive_loss_expected_gap (λ : ℝ) (positive : 0 < λ) (small : λ ≤ 1/10^7)
    (m : CoupledMeans λ (λ^3) (λ^4)) :
    λ^2 / 10^4 < m.withLossResolved := by
  sorry

theorem eventual_discordant_preference (scoreGap : ℕ → ℝ) (g : ℝ) (positive : 0 < g)
    (converges : Filter.Tendsto scoreGap Filter.atTop (nhds g)) :
    ∀ᶠ n in Filter.atTop, 0 < scoreGap n := by
  sorry

end ExclusionQuartetsChallenge
