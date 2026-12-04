import Mathlib

namespace RobustPlacement

noncomputable section

open scoped BigOperators

variable {X : Type*} [MetricSpace X]

/-- Path projection and midpoint identities in the geometric realization of a tree. -/
structure TreePaths (X : Type*) [MetricSpace X] where
  midpoint : X → X → X
  project : X → X → X → X
  projected_on_path : ∀ x a b, dist a (project x a b) + dist (project x a b) b = dist a b
  through_left : ∀ x a b, dist x a = dist x (project x a b) + dist (project x a b) a
  through_right : ∀ x a b, dist x b = dist x (project x a b) + dist (project x a b) b
  through_midpoint : ∀ x a b,
    dist x (midpoint a b) = dist x (project x a b) + dist (project x a b) (midpoint a b)
  midpoint_coordinate : ∀ x a b,
    dist (project x a b) (midpoint a b) = |dist a (project x a b) - dist a b / 2|

def DiameterPair (S : Set X) (a b : X) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ dist a b

abbrev Atoms (X : Type*) := List (X × ℝ)

def mass (atoms : Atoms X) : ℝ := (atoms.map Prod.snd).sum

def moment (atoms : Atoms X) (f : X → ℝ) : ℝ :=
  (atoms.map (fun item => item.2 * f item.1)).sum

def risk (atoms : Atoms X) (x : X) : ℝ := moment atoms (dist x)

def UnitOn (S : Set X) (p : Atoms X) : Prop :=
  mass p = 1 ∧ ∀ item ∈ p, item.1 ∈ S ∧ 0 ≤ item.2

def weightedMedian (atoms : Atoms X) (x : X) : Prop := ∀ y, risk atoms x ≤ risk atoms y

def risks (observed : Atoms X) (tail : ℝ) (support : Set X) (x : X) : Set ℝ :=
  {z | ∃ p, UnitOn support p ∧ z = risk observed x + tail * risk p x}

def upperRisk (observed : Atoms X) (tail : ℝ) (support : Set X) (x : X) : ℝ :=
  sSup (risks observed tail support x)

noncomputable def restrictedMass (p : Atoms X) (A : Set X) : ℝ := by
  classical
  exact moment p fun y => if y ∈ A then 1 else 0

def scale (factor : ℝ) (p : Atoms X) : Atoms X :=
  p.map (fun item => (item.1, factor * item.2))

def threshold (q : ℝ) : ℝ := 1 - 1 / (2*q)

/-- A finite edge presentation after subdivision at all given point sites. -/
structure EdgePresentation (X : Type*) [MetricSpace X] (P : TreePaths X) where
  vertices : Finset X
  edges : ℕ
  length : Fin edges → ℝ
  pointAt : Fin edges → ℝ → X
  positive : ∀ e, 0 < length e
  covers : ∀ x, x ∈ vertices ∨ ∃ e t, t ∈ Set.Icc 0 (length e) ∧ x = pointAt e t
  ends : ∀ e, pointAt e 0 ∈ vertices ∧ pointAt e (length e) ∈ vertices
  slope : Fin edges → X → ℝ
  sign : ∀ e y, y ∈ vertices → slope e y = 1 ∨ slope e y = -1
  distance_linear : ∀ e y, y ∈ vertices → ∀ t ∈ Set.Icc 0 (length e),
    dist (pointAt e t) y = dist (pointAt e 0) y + slope e y * t
  opposite_tie_midpoint : ∀ e y z, y ∈ vertices → z ∈ vertices →
    slope e y ≠ slope e z → ∀ t ∈ Set.Icc 0 (length e),
    dist (pointAt e t) y = dist (pointAt e t) z → pointAt e t = P.midpoint y z

variable {m : ℕ}

def capFeasible (cap amount : Fin m → ℝ) (tail : ℝ) : Prop :=
  (∀ j, 0 ≤ amount j ∧ amount j ≤ cap j) ∧ ∑ j, amount j = tail

def fill : ℝ → List (ℝ × ℝ) → ℝ
  | _, [] => 0
  | left, row :: rest =>
    let amount := min left row.2
    amount * row.1 + fill (left - amount) rest

def cappedLosses (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ)
    (S : Fin m → Set X) (x : X) : Set ℝ :=
  {v | ∃ amount : Fin m → ℝ, capFeasible cap amount tail ∧
    ∃ laws : Fin m → Atoms X, (∀ j, UnitOn (S j) (laws j)) ∧
    v = risk observed x + ∑ j, amount j * risk (laws j) x}

def cappedRisk (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ)
    (S : Fin m → Set X) (x : X) : ℝ := sSup (cappedLosses observed tail cap S x)

noncomputable def candidates (P : TreePaths X) (E : EdgePresentation X P)
    (a b : Fin m → X) : Set X :=
  {x | x ∈ E.vertices ∨ ∃ j k : Fin m, ∃ y ∈ ({a j, b j} : Set X),
      ∃ z ∈ ({a k, b k} : Set X), x = P.midpoint y z}

noncomputable def capIn (cap : Fin m → ℝ) (S : Fin m → Set X) (H : Set X) : ℝ := by
  classical
  exact ∑ j, if (S j ∩ H).Nonempty then cap j else 0

noncomputable def capOut (cap : Fin m → ℝ) (S : Fin m → Set X) (H : Set X) : ℝ := by
  classical
  exact ∑ j, if (S j \ H).Nonempty then cap j else 0

noncomputable def regionWeights (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ)
    (S : Fin m → Set X) (H : Set X) : Set ℝ :=
  {v | ∃ amount : Fin m → ℝ, capFeasible cap amount tail ∧
    ∃ laws : Fin m → Atoms X, (∀ j, UnitOn (S j) (laws j)) ∧
    v = restrictedMass observed H + ∑ j, amount j * restrictedMass (laws j) H}

theorem diameter_midpoint (P : TreePaths X) (S : Set X) (a b : X)
    (h : DiameterPair S a b) (x : X) :
    IsGreatest (dist x '' S) (dist x (P.midpoint a b) + dist a b / 2) := by
  sorry

theorem sharp_risk_interval (P : TreePaths X) (S : Set X) (a b : X)
    (h : DiameterPair S a b) (observed : Atoms X) (tail : ℝ) (ht : 0 ≤ tail)
    (x near : X) (hn : near ∈ S) (hmin : ∀ y ∈ S, dist x near ≤ dist x y) :
    IsLeast (risks observed tail S x) (risk observed x + tail * dist x near) ∧
    IsGreatest (risks observed tail S x)
      (risk observed x + tail * (dist x (P.midpoint a b) + dist a b / 2)) := by
  sorry

theorem minimax_is_weighted_median (P : TreePaths X) (S : Set X) (a b : X)
    (h : DiameterPair S a b) (observed : Atoms X) (tail : ℝ) (ht : 0 ≤ tail)
    (x : X) :
    (∀ y, upperRisk observed tail S x ≤ upperRisk observed tail S y) ↔
    weightedMedian ((P.midpoint a b, tail) :: observed) x := by
  sorry

theorem edge_sensitivity_threshold (tail q : ℝ) (hq : 1/2 < q) :
    1 / 2 < (1 - tail) * q ↔ tail < threshold q := by
  sorry

theorem capped_greedy_score (cap radius : Fin m → ℝ) (tail : ℝ)
    (hc : ∀ j, 0 ≤ cap j) (ht : 0 ≤ tail ∧ tail ≤ ∑ j, cap j)
    (order : List (Fin m)) (hp : order.Perm (List.ofFn id))
    (hs : order.Pairwise (fun j k => radius k ≤ radius j)) :
    IsGreatest {v | ∃ amount, capFeasible cap amount tail ∧ v = ∑ j, amount j * radius j}
      (fill tail (order.map (fun j => (radius j, cap j)))) := by
  sorry

theorem capped_radius_formula (P : TreePaths X) (observed : Atoms X) (tail : ℝ)
    (cap : Fin m → ℝ) (S : Fin m → Set X) (a b : Fin m → X)
    (hd : ∀ j, DiameterPair (S j) (a j) (b j))
    (hc : ∀ j, 0 ≤ cap j) (ht : 0 ≤ tail ∧ tail ≤ ∑ j, cap j) (x : X)
    (order : List (Fin m)) (hp : order.Perm (List.ofFn id))
    (hs : order.Pairwise (fun j k => max (dist x (a k)) (dist x (b k)) ≤
      max (dist x (a j)) (dist x (b j)))) :
    cappedRisk observed tail cap S x = risk observed x +
      fill tail (order.map (fun j => (max (dist x (a j)) (dist x (b j)), cap j))) := by
  sorry

theorem capped_minimum_at_candidate (P : TreePaths X) (E : EdgePresentation X P)
    (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ) (S : Fin m → Set X)
    (a b : Fin m → X) (ha : ∀ j, a j ∈ E.vertices ∧ b j ∈ E.vertices)
    (hd : ∀ j, DiameterPair (S j) (a j) (b j))
    (ho : ∀ item ∈ observed, item.1 ∈ E.vertices ∧ 0 ≤ item.2)
    (hc : ∀ j, 0 ≤ cap j) (ht : 0 ≤ tail ∧ tail ≤ ∑ j, cap j)
    (hn : Nonempty X) :
    ∃ x ∈ candidates P E a b, ∀ y,
      cappedRisk observed tail cap S x ≤ cappedRisk observed tail cap S y := by
  sorry

theorem sharp_region_weights (observed : Atoms X) (tail : ℝ) (cap : Fin m → ℝ)
    (S : Fin m → Set X) (H : Set X) (hs : ∀ j, (S j).Nonempty)
    (hc : ∀ j, 0 ≤ cap j) (ht : 0 ≤ tail ∧ tail ≤ ∑ j, cap j) :
    IsLeast (regionWeights observed tail cap S H)
      (restrictedMass observed H + max 0 (tail - capOut cap S H)) ∧
    IsGreatest (regionWeights observed tail cap S H)
      (restrictedMass observed H + min tail (capIn cap S H)) := by
  sorry

end

end RobustPlacement
