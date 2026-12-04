import Mathlib

/-! Draft statement file for roch2012.3. Probability is integrated against
the product of Lebesgue measure on ordered ages and counting measure on
labelled merge histories. The ten proof bodies are intentionally deferred. -/

open MeasureTheory Filter Finset
open scoped BigOperators Topology Interval

namespace MultialleleTriples

inductive Pair | ab | ac | bc
  deriving DecidableEq, Fintype

def Pair.left : Pair → Fin 3
  | .ab | .ac => 0
  | .bc => 1

def Pair.right : Pair → Fin 3
  | .ab => 1
  | .ac | .bc => 2

def Pair.colors (p : Pair) : Finset (Fin 3) := {p.left, p.right}

abbrev Sample (k : ℕ) := Fin 3 × Fin k
abbrev Block (k : ℕ) := Finset (Sample k)
abbrev Partition (k : ℕ) := Finset (Block k)
abbrev Index (k : ℕ) := Fin (3 * k - 1)
abbrev Ranking (k : ℕ) := Index k → Finset (Block k)
abbrev Times (k : ℕ) := Index k → ℝ

structure Genealogy (k : ℕ) where
  merges : Ranking k
  ages : Times k

def initial (k : ℕ) : Partition k :=
  univ.image (fun x : Sample k => {x})

def applyMerge {k : ℕ} (π : Partition k) (m : Finset (Block k)) : Partition k :=
  (π \ m) ∪ {m.biUnion id}

def before {k : ℕ} (g : Genealogy k) (j : ℕ) : Partition k :=
  (List.finRange (3 * k - 1)).foldl
    (fun π i => if i.val < j then applyMerge π (g.merges i) else π) (initial k)

noncomputable def stateAt {k : ℕ} (g : Genealogy k) (u : ℝ) : Partition k :=
  (List.finRange (3 * k - 1)).foldl
    (fun π i => if g.ages i ≤ u then applyMerge π (g.merges i) else π) (initial k)

def blockColors {k : ℕ} (B : Block k) : Finset (Fin 3) := B.image Prod.fst

def permitted {k : ℕ} (a b : ℝ) (h : Option Pair) (u : ℝ)
    (m : Finset (Block k)) : Prop :=
  let c := blockColors (m.biUnion id)
  b ≤ u ∨ c.card ≤ 1 ∨ ∃ p : Pair, h = some p ∧ a ≤ u ∧ c ⊆ p.colors

noncomputable def exitRate {k : ℕ} (a b : ℝ) (h : Option Pair) (u : ℝ)
    (π : Partition k) : ℝ := by
  classical
  exact ((π.powersetCard 2).filter (permitted a b h u)).card

def rankedSupport {k : ℕ} (a b : ℝ) (h : Option Pair) (g : Genealogy k) : Prop :=
  StrictMono g.ages ∧ (∀ j, 0 < g.ages j) ∧
    ∀ j, (g.merges j).card = 2 ∧ g.merges j ⊆ before g j.val ∧
      permitted a b h (g.ages j) (g.merges j)

noncomputable def height {k : ℕ} (g : Genealogy k) : ℝ :=
  univ.fold max 0 g.ages

noncomputable def density {k : ℕ} (a b : ℝ) (h : Option Pair) (g : Genealogy k) : ℝ := by
  classical
  exact if rankedSupport a b h g then
    Real.exp (-(∫ u in (0 : ℝ)..height g, exitRate a b h u (stateAt g u)))
  else 0

noncomputable def avg {k : ℕ} (a b : ℝ) (h : Option Pair) (f : Genealogy k → ℝ) : ℝ :=
  ∑ ranking : Ranking k, ∫ ages : Times k, density a b h ⟨ranking, ages⟩ * f ⟨ranking, ages⟩

noncomputable def crossTime {k : ℕ} (g : Genealogy k) (x y : Sample k) : ℝ := by
  classical
  exact univ.fold min (height g)
    (fun i => if ∃ B ∈ before g (i.val + 1), x ∈ B ∧ y ∈ B then g.ages i else height g)

noncomputable def shallow {k : ℕ} (g : Genealogy k) (p : Pair) : ℝ :=
  univ.fold min (height g)
    (fun ij : Fin k × Fin k => crossTime g (p.left, ij.1) (p.right, ij.2))

noncomputable def pairMean {k : ℕ} (g : Genealogy k) (p : Pair) : ℝ :=
  (∑ ij : Fin k × Fin k, crossTime g (p.left, ij.1) (p.right, ij.2)) / (k : ℝ)^2

noncomputable def exposure {k : ℕ} (a b : ℝ) (g : Genealogy k) (p : Pair) : ℝ := by
  classical
  let count := fun (i : Fin 3) u =>
    ((stateAt g u).filter fun B => blockColors B = {i}).card
  exact ∫ u in a..b, (count p.left u : ℝ) * (count p.right u : ℝ)

noncomputable def weight {k : ℕ} (a b : ℝ) (g : Genealogy k) (p : Pair) : ℝ :=
  Real.exp (-exposure a b g p)

noncomputable def survival (k : ℕ) (a b : ℝ) : ℝ :=
  avg (k := k) a b none (fun g => weight a b g .ab)

noncomputable def affinity (k : ℕ) (a b : ℝ) : ℝ :=
  avg (k := k) a b none (fun g => Real.sqrt (weight a b g .ab * weight a b g .ac))

abbrev SampleData (k L : ℕ) := Fin L → Genealogy k
abbrev Rule (k L : ℕ) := SampleData k L → Pair → ℝ

noncomputable def voteOver (f : Pair → ℝ) (p : Pair) : ℝ := by
  classical
  let win := univ.filter (fun i => ∀ j, f i ≤ f j)
  exact if p ∈ win then 1 / (win.card : ℝ) else 0

noncomputable def glass {k L : ℕ} (x : SampleData k L) : Pair → ℝ :=
  voteOver (fun p => univ.fold min (∑ i, height (x i)) (fun i => shallow (x i) p))

noncomputable def profile {k L : ℕ} (x : SampleData k L) : Pair → ℝ :=
  voteOver (fun p => -(sSup {m : ℝ | ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧
    m = ∏ i, density u v (some p) (x i)}))

noncomputable def known {k L : ℕ} (a b : ℝ) (x : SampleData k L) : Pair → ℝ :=
  voteOver (fun p => -(∏ i, density a b (some p) (x i)))

noncomputable def collapsed {k L : ℕ} (x : SampleData k L) : Pair → ℝ :=
  voteOver (fun p => -(∑ i, voteOver (shallow (x i)) p))

noncomputable def meanRule {k L : ℕ} (stat : Genealogy k → Pair → ℝ)
    (x : SampleData k L) : Pair → ℝ :=
  voteOver (fun p => ∑ i, stat (x i) p)

noncomputable def risk {k L : ℕ} (a b : ℝ) (h : Pair) (est : Rule k L) : ℝ :=
  ∑ r : Fin L → Ranking k, ∫ u : Fin L → Times k,
    let x : SampleData k L := fun i => ⟨r i, u i⟩
    (∏ i, density a b (some h) (x i)) * (1 - est x h)

def exponent (riskAt : ℕ → ℝ) (value : ℝ) : Prop :=
  Tendsto (fun L : ℕ => -Real.log (riskAt L) / (L : ℝ)) atTop (𝓝 value)

def worstRisk (asFunction : Pair → ℝ) : ℝ := sSup (Set.range asFunction)

noncomputable def voteSuccess (k : ℕ) (a b : ℝ) : ℝ :=
  avg (k := k) a b (some .ab) (fun g => voteOver (shallow g) .ab)

noncomputable def moment {k : ℕ} (a b : ℝ) (stat : Genealogy k → Pair → ℝ) (s : ℝ) : ℝ :=
  avg a b (some .ab) (fun g => Real.exp (s * (stat g .ab - stat g .ac)))

def Count (k : ℕ) := Fin 3 → Fin (k + 1)

noncomputable def killed {k : ℕ} (v : Count k → ℝ) (f : Count k → ℝ)
    (n : Count k) : ℝ :=
  (∑ i : Fin 3, ((n i).val.choose 2 : ℝ) *
    (f (Function.update n i ⟨(n i).val - 1, by omega⟩) - f n)) - v n * f n

noncomputable def semigroup {k : ℕ} (time : ℝ) (v : Count k → ℝ) (f : Count k → ℝ)
    (n : Count k) : ℝ :=
  ∑' j : ℕ, (time^j / (j.factorial : ℝ)) * ((killed v)^[j] f) n


inductive Statistic | sc | steac
  deriving DecidableEq

noncomputable def Statistic.score {k : ℕ} : Statistic → Genealogy k → Pair → ℝ
  | .sc => shallow
  | .steac => pairMean

noncomputable def outstanding {k : ℕ} (stat : Statistic) (π : Partition k) (p : Pair) : ℝ := by
  classical
  exact match stat with
  | .sc => if ∃ B ∈ π, p.colors ⊆ blockColors B then 0 else 1
  | .steac =>
    1 - (∑ B ∈ π, ((B.filter (fun x => x.1 = p.left)).card : ℝ) *
      ((B.filter (fun x => x.1 = p.right)).card : ℝ)) / (k : ℝ)^2

noncomputable def contrastRate {k : ℕ} (stat : Statistic) (π : Partition k) : ℝ :=
  outstanding stat π .ab - outstanding stat π .ac

noncomputable def partitionGenerator {k : ℕ} (age tilt : ℝ) (stat : Statistic)
    (f : Partition k → ℝ) (π : Partition k) : ℝ := by
  classical
  exact (∑ m ∈ (π.powersetCard 2).filter (permitted (1/2) 2 (some .ab) age),
    (f (applyMerge π m) - f π)) + tilt * contrastRate stat π * f π

noncomputable def partitionSemigroup {k : ℕ} (duration age tilt : ℝ) (stat : Statistic)
    (f : Partition k → ℝ) (π : Partition k) : ℝ :=
  ∑' j : ℕ, (duration^j / (j.factorial : ℝ)) *
    ((partitionGenerator age tilt stat)^[j] f) π

noncomputable def rootMoment {k : ℕ} (stat : Statistic) (s : ℝ) :
    ℕ → Partition k → ℝ
  | 0, _ => 1
  | fuel+1, π =>
    if π.card ≤ 1 then 1 else
      (∑ m ∈ π.powersetCard 2, rootMoment stat s fuel (applyMerge π m)) /
        ((π.card.choose 2 : ℝ) - s * contrastRate stat π)

theorem common_density {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (g : Genealogy k) (h : Pair) (hdeep : rankedSupport a b none g) :
    density a b (some h) g = density a b none g * weight a b g h := by
  sorry

theorem count_formulae {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    let start : Count k := fun _ => ⟨k, by omega⟩
    let v₁ : Count k → ℝ := fun n => (n 0).val * ((n 1).val : ℝ)
    let v₂ : Count k → ℝ := fun n => (n 0).val * (((n 1).val : ℝ) + (n 2).val) / 2
    survival k a b = semigroup a 0 (semigroup (b-a) v₁ 1) start ∧
      affinity k a b = semigroup a 0 (semigroup (b-a) v₂ 1) start := by
  sorry

theorem glass_bounds {k L : ℕ} (hk : 0 < k) (hL : 0 < L) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    2 / ((3*k).choose 2 : ℝ) * survival k a b ^ L ≤ risk a b .ab (@glass k L) ∧
      risk a b .ab (@glass k L) ≤ survival k a b ^ L := by
  sorry

theorem glass_profile_exponents {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    exponent (fun L => risk a b .ab (@glass k L)) (-Real.log (survival k a b)) ∧
    exponent (fun L => risk a b .ab (@profile k L)) (-Real.log (survival k a b)) := by
  sorry

theorem known_time_minimax {k L : ℕ} (hk : 0 < k) (hL : 0 < L) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (other : Rule k L)
    (hprob : ∀ x, (∀ p, 0 ≤ other x p) ∧ ∑ p, other x p = 1)
    (hmeas : ∀ (r : Fin L → Ranking k) p,
      Measurable (fun u : Fin L → Times k => other (fun i => ⟨r i, u i⟩) p)) :
    worstRisk (fun h => risk a b h (known a b : Rule k L)) ≤
      worstRisk (fun h => risk a b h other) := by
  sorry

theorem known_time_exponent {k : ℕ} (hk : 0 < k) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    exponent (fun L => risk a b .ab (@known k L a b)) (-Real.log (affinity k a b)) ∧
    (k = 1 → affinity k a b = Real.exp (a - b) ∧ survival k a b = Real.exp (a - b)) ∧
    (2 ≤ k → -Real.log (survival k a b) < -Real.log (affinity k a b)) := by
  sorry

theorem small_internal_gain {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 ≤ a) :
    let timeCount := fun g : Genealogy k =>
      (((stateAt g a).filter fun B => blockColors B = {0}).card : ℝ)
    let mean := avg a a none timeCount
    let second := avg a a none (fun g => timeCount g ^ 2)
    Tendsto (fun t : ℝ => (Real.log (survival k a (a+t)) -
      Real.log (affinity k a (a+t))) / t^2) (𝓝[>] 0)
      (second * (second - mean^2) / 4) := by
  sorry

theorem collapsed_exponent {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    let r := voteSuccess k a b
    let q := (1-r)/2
    1/3 < r ∧ r < 1 ∧
      exponent (fun L => risk a b .ab (@collapsed k L))
        (-Real.log (q + 2 * Real.sqrt (r*q))) := by
  sorry


theorem moment_semigroup {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (stat : Statistic) {s : ℝ} (hs : |s| < 1) :
    moment a b (stat.score : Genealogy k → Pair → ℝ) s =
      partitionSemigroup a 0 0 stat
        (partitionSemigroup (b-a) 1 s stat (rootMoment stat s (3*k))) (initial k) := by
  sorry

theorem mean_exponents {k : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ stat : Genealogy k → Pair → ℝ, (stat = shallow ∨ stat = pairMean) →
      exponent (fun L => risk a b .ab (meanRule stat : Rule k L))
        (-Real.log (sInf ((moment a b stat) '' Set.Ico 0 1))) := by
  sorry

end MultialleleTriples
