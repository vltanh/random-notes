import Mathlib

/-! Draft statements for the fixed-mutation-rate three-species JC model.
The alphabet here comprises five site equality patterns. Its sufficiency
for raw nucleotide likelihood is proved in the manuscript. -/

open MeasureTheory Filter Finset
open scoped BigOperators Topology Interval

namespace FiniteSiteTriples

inductive Pair | ab | ac | bc
  deriving DecidableEq, Fintype

def Pair.code : Pair → Fin 5
  | .ab => 1
  | .ac => 2
  | .bc => 3

structure Model where
  a : ℝ
  b : ℝ
  theta : ℝ
  ha : 0 < a
  hab : a < b
  htheta : 0 < theta

def branch (g : Model) : ℝ := g.b - g.a

noncomputable def matchProb (g : Model) (d : ℝ) : ℝ :=
  (1 + 3 * Real.exp (-2*g.theta*d)) / 4

noncomputable def mismatchProb (g : Model) (d : ℝ) : ℝ := 1 - matchProb g d

noncomputable def zeroMass (g : Model) (d : ℝ) (m : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (matchProb g (d+x))^m

noncomputable def kappa (g : Model) (d : ℝ) : ℝ :=
  matchProb g d / ((3/2 : ℝ) * g.theta * Real.exp (-2*g.theta*d))

noncomputable def intensity (g : Model) (L m : ℕ) : ℝ :=
  (L : ℝ) * (matchProb g g.b)^m / (m : ℝ)

noncomputable def jointSite (g : Model) (y w : ℝ) (first : Pair) (p : Fin 5) : ℝ :=
  let allMatch := (1 + 3*(Real.exp (-2*g.theta*y) + 2*Real.exp (-2*g.theta*w))
    + 6*Real.exp (-g.theta*(y + 2*w))) / 16
  let byPair := fun i : Pair => matchProb g (if i = first then y else w)
  if p = 0 then allMatch else
    if p = 4 then 1 - (∑ i, byPair i) + 2*allMatch
    else ∑ i, if p = i.code then byPair i - allMatch else 0

abbrev Locus (m : ℕ) := Fin m → Fin 5
abbrev Sample (L m : ℕ) := Fin L → Locus m
abbrev Estimator (L m : ℕ) := Sample L m → Pair → ℝ

noncomputable def condMass {m : ℕ} (g : Model) (y w : ℝ) (first : Pair)
    (x : Locus m) : ℝ :=
  ∏ j, jointSite g y w first (x j)

noncomputable def earlyMass {m : ℕ} (g : Model) (h : Pair) (x : Locus m) : ℝ :=
  ∫ u in (0 : ℝ)..branch g, Real.exp (-u) *
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * condMass g (g.a+u) (g.b+v) h x)

noncomputable def lateMass {m : ℕ} (g : Model) (x : Locus m) : ℝ :=
  Real.exp (-branch g) * ∑ i : Pair, ∫ u in Set.Ioi (0 : ℝ), Real.exp (-3*u) *
    (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * condMass g (g.b+u) (g.b+u+v) i x)

noncomputable def locusMass {m : ℕ} (g : Model) (h : Pair) (x : Locus m) : ℝ :=
  lateMass g x + earlyMass g h x

noncomputable def hamming {m : ℕ} (x : Locus m) (p : Pair) : ℝ :=
  ((univ.filter fun i : Fin m => x i ≠ 0 ∧ x i ≠ p.code).card : ℝ) / (m : ℝ)

noncomputable def winners (scores : Pair → ℝ) : Finset Pair := by
  classical
  exact univ.filter fun p => ∀ q, scores p ≤ scores q

noncomputable def choice (scores : Pair → ℝ) (breakTies : Bool) (h : Pair) : ℝ :=
  if h ∈ winners scores ∧ (breakTies = true ∨ (winners scores).card = 1)
  then (1 : ℝ) / ((winners scores).card : ℝ) else 0

noncomputable def glass {L m : ℕ} (breakTies : Bool) (x : Sample L m) : Pair → ℝ :=
  choice (fun p => univ.fold min 1 (fun i => hamming (x i) p)) breakTies

noncomputable def treeScore {m : ℕ} (x : Locus m) (localSister p : Pair) : ℝ :=
  if p = localSister then hamming x p
  else (∑ q ∈ univ.erase localSister, hamming x q) / 2

noncomputable def treeGlass {L m : ℕ} (breakTies : Bool) (x : Sample L m) (h : Pair) : ℝ :=
  ∑ localSister : Fin L → Pair,
    (∏ i, choice (hamming (x i)) true (localSister i)) *
      choice (fun p => univ.fold min 1 (fun i => treeScore (x i) (localSister i) p)) breakTies h

noncomputable def likelihood {L m : ℕ} (g : Model) (x : Sample L m) : Pair → ℝ :=
  choice (fun p => -(∏ i, locusMass g p (x i))) true

noncomputable def profiled {L m : ℕ} (x : Sample L m) : Pair → ℝ :=
  choice (fun p => -(sSup (Set.range fun g : Model => ∏ i, locusMass g p (x i)))) true

noncomputable def risk {L m : ℕ} (g : Model) (h : Pair) (f : Estimator L m) : ℝ :=
  ∑ x : Sample L m, (∏ j, locusMass g h (x j)) * (1 - f x h)

noncomputable def pairAffinity (g : Model) (m : ℕ) : ℝ :=
  ∑ x : Locus m, Real.sqrt (locusMass g .ab x * locusMass g .ac x)

noncomputable def info (g : Model) (m : ℕ) : ℝ := -Real.log (pairAffinity g m)

noncomputable def pairMatchOverlap (g : Model) (m : ℕ) : ℝ :=
  locusMass g .ab (fun _ : Fin m => 0)

noncomputable def boundaryRisk (g : Model) (rate : ℝ) (breakTies : Bool) : ℝ :=
  let z := 1 - Real.exp (-kappa g g.b * rate)
  if breakTies then z - z^2/3 else 2*z - z^2

noncomputable def lowerTail (g : Model) (d x : ℝ) (m : ℕ) : ℝ :=
  ∫ e in Set.Ioi (0 : ℝ), Real.exp (-e) *
    (∑ j ∈ (range (m+1)).filter (fun j => (j : ℝ) ≤ (m : ℝ)*x),
      (m.choose j : ℝ) * (mismatchProb g (d+e))^j * (matchProb g (d+e))^(m-j))

noncomputable def binaryKL (x q : ℝ) : ℝ :=
  x * Real.log (x/q) + (1-x) * Real.log ((1-x)/(1-q))

noncomputable def pairZeroCounts {L m : ℕ} (x : Sample L m) (p : Pair) : ℕ :=
  (univ.filter (fun i : Fin L => hamming (x i) p = 0)).card

noncomputable def poissonMass (mu : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-mu) * mu^n / (n.factorial : ℝ)

theorem pair_match_formula (g : Model) {d : ℝ} (hd : 0 ≤ d) (m : ℕ) :
    zeroMass g d m = (1/4 : ℝ)^m * ∑ j ∈ range (m+1),
      (m.choose j : ℝ) * 3^j * Real.exp (-2*g.theta*d*j) / (1 + 2*g.theta*j) := by
  sorry

theorem pair_match_asymptotic (g : Model) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun m : ℕ => (m : ℝ) * zeroMass g d m / (matchProb g d)^m)
      atTop (𝓝 (kappa g d)) := by
  sorry

theorem mismatch_rate (g : Model) {d x : ℝ} (hd : 0 ≤ d) (hx : 0 < x)
    (hxd : x < mismatchProb g d) :
    Tendsto (fun m : ℕ => -Real.log (lowerTail g d x m) / (m : ℝ))
      atTop (𝓝 (binaryKL x (mismatchProb g d))) := by
  sorry

theorem finite_zero_risk (g : Model) (L m : ℕ) (hL : 0 < L) (hm : 0 < m) :
    let u := zeroMass g g.b m
    let v := pairMatchOverlap g m
    |risk g .ab (@glass L m true) - (2-(1-u)^L-(1-2*u+v)^L)/3| ≤
      (1 - zeroMass g g.a m)^L := by
  sorry

theorem glass_finite_window (g : Model) (m : ℕ → ℕ) (hm : ∀ L, 0 < m L)
    {rate : ℝ} (hr : 0 ≤ rate)
    (hscale : Tendsto (fun L => intensity g L (m L)) atTop (𝓝 rate)) (ties : Bool) :
    Tendsto (fun L => risk g .ab (@glass L (m L) ties)) atTop
      (𝓝 (boundaryRisk g rate ties)) ∧
    Tendsto (fun L => risk g .ab (@treeGlass L (m L) ties)) atTop
      (𝓝 (boundaryRisk g rate ties)) := by
  sorry

theorem glass_above_intensity (g : Model) (m : ℕ → ℕ) (hm : ∀ L, 0 < m L)
    (hscale : Tendsto (fun L => intensity g L (m L)) atTop atTop) (ties : Bool) :
    let limit : ℝ := if ties then 2/3 else 1
    Tendsto (fun L => risk g .ab (@glass L (m L) ties)) atTop (𝓝 limit) ∧
    Tendsto (fun L => risk g .ab (@treeGlass L (m L) ties)) atTop (𝓝 limit) := by
  sorry

theorem zero_counts_poisson (g : Model) (m : ℕ → ℕ) (hm : ∀ L, 0 < m L)
    {rate : ℝ} (hr : 0 < rate)
    (hscale : Tendsto (fun L => intensity g L (m L)) atTop (𝓝 rate)) (i j : ℕ) :
    Tendsto (fun L => ∑ x : Sample L (m L), if pairZeroCounts x .ac = i ∧
      pairZeroCounts x .bc = j then ∏ l, locusMass g .ab (x l) else 0) atTop
      (𝓝 (poissonMass (kappa g g.b * rate) i * poissonMass (kappa g g.b * rate) j)) := by
  sorry

theorem likelihood_information (g : Model) :
    (∀ m : ℕ, 0 < m → 0 < info g 1 ∧ info g 1 ≤ info g m ∧ info g m < branch g) ∧
    Monotone (info g) ∧ Tendsto (info g) atTop (𝓝 (branch g)) := by
  sorry

theorem likelihood_minimax (g : Model) {L m : ℕ} (hL : 0 < L) (hm : 0 < m)
    (f : Estimator L m) (hf : ∀ x, (∀ p, 0 ≤ f x p) ∧ (∑ p, f x p) = 1) :
    sSup (Set.range fun h => risk g h (likelihood g : Estimator L m)) ≤
      sSup (Set.range fun h => risk g h f) := by
  sorry

theorem likelihood_exponent (g : Model) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun L : ℕ => -Real.log (risk g .ab (@likelihood L m g)) / (L : ℝ))
      atTop (𝓝 (info g m)) ∧
    ∀ L : ℕ, risk g .ab (@likelihood L m g) ≤ 2 * (pairAffinity g 1)^L := by
  sorry

noncomputable def matchGap (g : Model) : ℝ :=
  3 / (4*(1+2*g.theta)) * (Real.exp (-2*g.theta*g.a) - Real.exp (-2*g.theta*g.b))

theorem profiled_exponential_bound (g : Model) (L m : ℕ) (hL : 0 < L) (hm : 0 < m) :
    risk g .ab (@profiled L m) ≤ ((L+1 : ℕ) : ℝ)^((m+4).choose 4) *
      Real.exp (-(L : ℝ)*matchGap g ^ 2 / 16) := by
  sorry

theorem monomial_integrals (g : Model) (h j : ℝ) (hh : 0 ≤ h) (hj : 0 ≤ j) :
    (∫ u in (0 : ℝ)..branch g, ∫ v in Set.Ioi (0 : ℝ),
      Real.exp (-u-v-h*(g.a+u)-j*(g.b+v))) =
      Real.exp (-h*g.a-j*g.b) * (1-Real.exp (-(1+h)*branch g))/((1+h)*(1+j)) ∧
    (Real.exp (-branch g) * ∫ u in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ),
      Real.exp (-3*u-v-h*(g.b+u)-j*(g.b+u+v))) =
      Real.exp (-branch g-(h+j)*g.b)/((3+h+j)*(1+j)) := by
  sorry

end FiniteSiteTriples
