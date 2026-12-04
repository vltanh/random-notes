import Mathlib

namespace MaskedQuartets

open scoped BigOperators

abbrev Four (n : ℕ) := {q : Finset (Fin n) // q.card = 4}
variable {n m : ℕ}
variable {q : Four n}
abbrev Split (q : Four n) :=
  {p : Finset (Finset (Fin n)) // p.card = 2 ∧
    (∀ a ∈ p, a.card = 2) ∧ p.biUnion id = q.val}
abbrev Table (n : ℕ) := (q : Four n) → Option (Split q)

inductive Tree (n : ℕ) where
  | leaf (taxon : Fin n)
  | fork (left right : Tree n)

def taxa : Tree n → List (Fin n)
  | .leaf x => [x]
  | .fork l r => taxa l ++ taxa r

def Complete (t : Tree n) : Prop :=
  (taxa t).Nodup ∧ (taxa t).toFinset = Finset.univ

def SplitCharge (a b : Finset (Fin n)) (p : Split (n := n) q) : Prop :=
  let exterior := Finset.univ \ (a ∪ b)
  (∃ x ∈ p.val, ∃ y ∈ p.val, x ≠ y ∧ x ⊆ a ∧ y ⊆ b) ∨
  (∃ x ∈ p.val, ∃ y ∈ p.val, x ≠ y ∧
    ((x ⊆ a ∧ (y ∩ b).card = 1) ∨ (x ⊆ b ∧ (y ∩ a).card = 1)) ∧
    (y ∩ exterior).card = 1)

def Displays (p : Split (n := n) q) : Tree n → Prop
  | .leaf _ => False
  | .fork l r => SplitCharge (taxa l).toFinset (taxa r).toFinset p ∨
      Displays p l ∨ Displays p r

noncomputable def observed (table : Table n) : Finset (Four n) := by
  classical
  exact Finset.univ.filter fun q => (table q).isSome

noncomputable def agreement (table : Table n) (tree : Tree n) : ℕ := by
  classical
  exact (Finset.univ.filter fun q => ∃ p, table q = some p ∧ Displays p tree).card

noncomputable def bestAgreement (table : Table n) : ℕ :=
  sSup {k | ∃ tree : Tree n, Complete tree ∧ agreement table tree = k}

noncomputable def density (table : Table n) : ℝ :=
  (observed table).card / ((Nat.choose n 4 : ℕ) : ℝ)

noncomputable def score (table : Table n) : ℝ :=
  (bestAgreement table : ℝ) / ((Nat.choose n 4 : ℕ) : ℝ)

noncomputable def distance (table : Table n) : ℝ := density table - score table
noncomputable def relativeDistance (table : Table n) : ℝ := distance table / density table

def Compatible (table : Table n) : Prop :=
  ∃ tree : Tree n, Complete tree ∧ ∀ q p, table q = some p → Displays p tree

noncomputable def alpha (n : ℕ) : ℝ :=
  (24 * (Nat.choose n 4 : ℝ)) / (n : ℝ)^4

noncomputable def sample (table : Table n) (draw : Fin m → Fin n) : Table m := by
  classical
  intro q
  by_cases h : (q.val.image draw).card = 4
  · let original : Four n := ⟨q.val.image draw, h⟩
    match table original with
    | none => exact none
    | some p =>
      exact if hex : ∃ v : Split q, v.val.image (fun a => a.image draw) = p.val
        then some (Classical.choose hex) else none
  · exact none

noncomputable def eventFraction {α : Type*} [Fintype α] (event : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter event).card : ℝ) / (Fintype.card α : ℝ)

noncomputable def boundScale (e : ℝ) : ℝ := e⁻¹ ^ 6 * Real.log (2 / e) ^ 2

noncomputable def queryScale (e delta : ℝ) : ℝ :=
  e⁻¹ ^ 24 * Real.log (2 / e) ^ 8 * Real.log (1 / delta)

noncomputable def median {r : ℕ} (values : Fin r → ℝ) : ℝ := by
  classical
  exact sInf {x | ∃ j, values j = x ∧
    r ≤ 2 * (Finset.univ.filter fun i => values i ≤ x).card}

noncomputable def localScore (table : Table n) (a b : Finset (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun q => ∃ p, table q = some p ∧ SplitCharge a b p).card

noncomputable def dynamicScore (table : Table n) : ℕ → Finset (Fin n) → ℕ
  | 0, _ => 0
  | fuel + 1, c => sSup {k | ∃ a : Finset (Fin n), a ⊆ c ∧ a.Nonempty ∧
      (c \ a).Nonempty ∧
      k = dynamicScore table fuel a + dynamicScore table fuel (c \ a) +
        localScore table a (c \ a)}

inductive Strategy (n : ℕ) where
  | decide (accept : Bool)
  | query (q : Four n) (continue : Option (Split q) → Strategy n)

def run (table : Table n) : Strategy n → Bool
  | .decide answer => answer
  | .query q continue => run table (continue (table q))

def UsesAtMost : ℕ → Strategy n → Prop
  | _, .decide _ => True
  | 0, .query _ _ => False
  | budget + 1, .query _ continue => ∀ reply, UsesAtMost budget (continue reply)

open MeasureTheory in
noncomputable def acceptProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (strategy : Ω → Strategy n) (table : Table n) : ℝ :=
  (μ {ω | run table (strategy ω) = true}).toReal

-- The definitions and theorem statements are a draft. Compilation is deferred.

theorem compatibility_iff_zero_distance {n : ℕ} (hn : 4 ≤ n) (table : Table n) :
    Compatible table ↔ distance table = 0 := by
  sorry

theorem dynamic_score_exact {n : ℕ} (hn : 4 ≤ n) (table : Table n) :
    dynamicScore table n Finset.univ = bestAgreement table := by
  sorry

theorem compatible_sample {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (table : Table n) (draw : Fin m → Fin n) (h : Compatible table) :
    Compatible (sample table draw) := by
  sorry

theorem estimate_with_polynomial_sample :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, 0 < e → e < 1 →
      ∃ m : ℕ, 4 ≤ m ∧ (m : ℝ) ≤ C * boundScale e ∧
        ∀ n : ℕ, 4 ≤ n → ∀ table : Table n,
          (2 / 3 : ℝ) ≤ eventFraction (fun draw : Fin m → Fin n =>
            |alpha m * score (sample table draw) / alpha n - score table| ≤ e ∧
            |alpha m * density (sample table draw) / alpha n - density table| ≤ e) := by
  sorry

theorem one_sided_nonadaptive_sample_test :
    ∃ C : ℝ, 0 < C ∧ ∀ tau : ℝ, 0 < tau → tau < 1 →
      ∃ m : ℕ, 4 ≤ m ∧ (m : ℝ) ≤ C * boundScale tau ∧
        ∀ n : ℕ, 4 ≤ n → ∀ table : Table n,
          (Compatible table →
            ∀ draw : Fin m → Fin n, Compatible (sample table draw)) ∧
          (tau ≤ distance table → (2 / 3 : ℝ) ≤ eventFraction
            (fun draw : Fin m → Fin n => ¬Compatible (sample table draw))) := by
  sorry

theorem amplified_one_sided :
    ∃ C : ℝ, 0 < C ∧ ∀ tau delta : ℝ, 0 < tau → tau < 1 → 0 < delta → delta ≤ 1/3 →
      ∃ m r : ℕ, 4 ≤ m ∧ 1 ≤ r ∧
        (r * Nat.choose m 4 : ℝ) ≤ C * queryScale tau delta ∧
        ∀ n : ℕ, 4 ≤ n → ∀ table : Table n,
          (Compatible table → ∀ draws : Fin r → Fin m → Fin n,
            ∀ i, Compatible (sample table (draws i))) ∧
          (tau ≤ distance table → 1 - delta ≤ eventFraction
            (fun draws : Fin r → Fin m → Fin n =>
              ∃ i, ¬Compatible (sample table (draws i)))) := by
  sorry

theorem amplified_distance_and_density :
    ∃ C : ℝ, 0 < C ∧ ∀ e delta : ℝ, 0 < e → e < 1 → 0 < delta → delta ≤ 1/3 →
      ∃ m r : ℕ, 4 ≤ m ∧ 1 ≤ r ∧
        (r * Nat.choose m 4 : ℝ) ≤ C * queryScale e delta ∧
        ∀ n : ℕ, 4 ≤ n → ∀ table : Table n,
          1 - delta ≤ eventFraction (fun draws : Fin r → Fin m → Fin n =>
            let d i := alpha m * distance (sample table (draws i)) / alpha n
            let rho i := alpha m * density (sample table (draws i)) / alpha n
            |median d - distance table| ≤ e ∧ |median rho - density table| ≤ e) := by
  sorry

theorem relative_error_from_components (d rho dhat rhohat r u : ℝ)
    (hd : 0 ≤ d) (hle : d ≤ rho) (hr : 0 < r) (hfloor : r ≤ rho)
    (hu : 0 ≤ u) (husmall : u ≤ r/2)
    (h1 : |dhat - d| ≤ u) (h2 : |rhohat - rho| ≤ u) :
    |dhat / rhohat - d / rho| ≤ 4 * u / r := by
  sorry

open MeasureTheory in
theorem sparse_density_query_lower_bound {n b q : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (strategy : Ω → Strategy n) (delta : ℝ) (hb : 1 ≤ b) (hn : 5*b ≤ n)
    (hdelta : 0 < delta ∧ delta < 1/2)
    (hbudget : ∀ ω, UsesAtMost q (strategy ω))
    (hmeas : ∀ table : Table n, MeasurableSet {ω | run table (strategy ω) = true})
    (haccept : ∀ table : Table n,
      density table = (3 * (b : ℝ)^4) / (Nat.choose n 4 : ℝ) →
      Compatible table → 1 - delta ≤ acceptProbability μ strategy table)
    (hreject : ∀ table : Table n,
      density table = (3 * (b : ℝ)^4) / (Nat.choose n 4 : ℝ) →
      relativeDistance table = 1/3 → acceptProbability μ strategy table ≤ delta) :
    (1 - 2*delta) / ((3 * (b : ℝ)^4) / (Nat.choose n 4 : ℝ)) ≤ (q : ℝ) := by
  sorry

end MaskedQuartets
