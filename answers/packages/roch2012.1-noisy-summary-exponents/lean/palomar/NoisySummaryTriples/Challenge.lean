import Mathlib

/-! Draft statements for roch2012.1, the noisy-gene summary exponents.
The alphabet here comprises five site equality patterns. Its sufficiency
for raw nucleotide likelihood is proved in the manuscript. -/

open MeasureTheory Filter Finset
open scoped BigOperators Topology Interval

namespace NoisySummaryTriples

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

noncomputable def clippedAge {m : ℕ} (g : Model) (eta : ℝ) (x : Locus m) (p : Pair) : ℝ :=
  -Real.log (max (1 - 4*hamming x p/3) (Real.rpow ((m+1 : ℕ) : ℝ) (-eta))) / (2*g.theta)

noncomputable def ageProjection (v : Pair → ℝ) (h p : Pair) : ℝ :=
  if p = h then v h else (∑ j ∈ univ.erase h, v j)/2

noncomputable def ageScore {m : ℕ} (g : Model) (eta : ℝ) (x : Locus m) (h : Pair) : Pair → ℝ :=
  ageProjection (clippedAge g eta x) h

def Contrast := Pair → ℝ

noncomputable def supDist (v w : Contrast) : ℝ :=
  univ.fold max 0 (fun p => |v p - w p|)

noncomputable def voteScore {m : ℕ} (abstain : Bool) (x : Locus m) (h p : Pair) : ℝ :=
  if h = p ∧ (abstain = false ∨ (winners (hamming x)).card = 1) then 1 else 0

noncomputable def avgChoice {m : ℕ} (g : Model) (truth : Pair)
    (f : Locus m → Pair → ℝ) : ℝ :=
  ∑ x : Locus m, locusMass g truth x * ∑ h : Pair, choice (hamming x) true h * f x h

noncomputable def voteProb (g : Model) (m : ℕ) (abstain : Bool) (p : Pair) : ℝ :=
  avgChoice (m := m) g .ab (fun x h => voteScore abstain x h p)

noncomputable def meanMoment (g : Model) (eta : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  avgChoice (m := m) g .ab
    (fun x h => Real.exp (s*(ageScore g eta x h .ab - ageScore g eta x h .ac)))

noncomputable def summaryRisk {L m : ℕ} (g : Model) (truth : Pair)
    (f : Sample L m → (Fin L → Pair) → Pair → ℝ) : ℝ :=
  ∑ x : Sample L m, (∏ i, locusMass g truth (x i)) *
    ∑ ranks : Fin L → Pair, (∏ i, choice (hamming (x i)) true (ranks i)) * (1 - f x ranks truth)

noncomputable def voteRisk (g : Model) (L m : ℕ) (abstain : Bool) : ℝ :=
  summaryRisk (L := L) (m := m) g .ab
    (fun x h => choice (fun p => -(∑ i, voteScore abstain (x i) (h i) p)) true)

noncomputable def meanRisk (g : Model) (L m : ℕ) (eta : ℝ) : ℝ :=
  summaryRisk (L := L) (m := m) g .ab
    (fun x ranks => choice (fun p => ∑ i, ageScore g eta (x i) (ranks i) p) true)

noncomputable def oracleVote (g : Model) : ℝ :=
  let q := Real.exp (-branch g)/3
  let r := 1-2*q
  -Real.log (q + 2*Real.sqrt (r*q))

noncomputable def oracleMoment (g : Model) (s : ℝ) : ℝ :=
  (3*Real.exp (-s*branch g)-s^2*Real.exp (-branch g))/(3*(1-s^2))

noncomputable def oracleMean (g : Model) : ℝ :=
  -Real.log (sInf ((oracleMoment g) '' Set.Ico 0 1))

def exponent (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun L : ℕ => -Real.log (f L) / (L : ℝ)) atTop (𝓝 a)

abbrev Feature := ℝ × ℝ × ℕ

noncomputable def feature {m : ℕ} (g : Model) (eta : ℝ) (x : Locus m) (h : Pair) : Feature :=
  let d := clippedAge g eta x
  (d h, (∑ j ∈ univ.erase h, d j)/2, (winners (hamming x)).card)

noncomputable def jointFeature (g : Model) (eta : ℝ) (m : ℕ)
    (z : Feature) (h : Pair) : ℝ := by
  classical
  exact avgChoice (m := m) g .ab (fun x j => if j = h ∧ feature g eta x j = z then 1 else 0)

noncomputable def observedFeatures (g : Model) (eta : ℝ) (m : ℕ) : Finset Feature := by
  classical
  exact ((univ : Finset (Locus m × Pair)).filter
    (fun x => x.2 ∈ winners (hamming x.1))).image (fun x => feature g eta x.1 x.2)

noncomputable def calibration (g : Model) (eta : ℝ) (m : ℕ) (z : Feature) : ℝ :=
  Real.log (jointFeature g eta m z .ab / jointFeature g eta m z .ac)

noncomputable def calibratedRisk (g : Model) (L m : ℕ) (eta : ℝ) : ℝ :=
  summaryRisk (L := L) (m := m) g .ab
    (fun x h => choice (fun p => -(∑ i, if h i = p then
      calibration g eta m (feature g eta (x i) (h i)) else 0)) true)

noncomputable def compressedExponent (g : Model) (eta : ℝ) (m : ℕ) : ℝ :=
  -Real.log (∑ z ∈ observedFeatures g eta m,
    jointFeature g eta m z .ac +
      2*Real.sqrt (jointFeature g eta m z .ab * jointFeature g eta m z .ac))

noncomputable def fullExponent (g : Model) (m : ℕ) : ℝ :=
  -Real.log (∑ x : Locus m, Real.sqrt (locusMass g .ab x * locusMass g .ac x))

theorem fixed_vote_exponent (g : Model) {m : ℕ} (hm : 0 < m) (abstain : Bool) :
    let r := voteProb g m abstain .ab
    let q := voteProb g m abstain .ac
    0 < q ∧ q < r ∧ exponent (fun L => voteRisk g L m abstain)
      (-Real.log (1-r-q+2*Real.sqrt (r*q))) := by
  sorry

theorem fixed_mean_exponent (g : Model) {m : ℕ} (hm : 0 < m) {eta : ℝ} (hEta : 0 < eta) :
    let c := -Real.log (sInf ((meanMoment g eta m) '' Set.Ici 0))
    0 < c ∧ exponent (fun L => meanRisk g L m eta) c := by
  sorry

theorem upgma_stability (truth noise : Contrast) (a b eps : ℝ) (i j : Pair)
    (hab : a ≤ b) (hnoise : supDist noise truth ≤ eps)
    (hTruth : ∀ p, truth p = if p = i then a else b)
    (hRank : j ∈ winners noise) :
    supDist (ageProjection noise j) truth ≤ 3*eps := by
  sorry

theorem mean_moment_convergence (g : Model) {eta s : ℝ} (he0 : 0 < eta)
    (he1 : eta < 1/2) (hs : |s| < 1) :
    Tendsto (fun m : ℕ => meanMoment g eta m s) atTop (𝓝 (oracleMoment g s)) := by
  sorry

theorem growing_vote_exponent (g : Model) (m : ℕ → ℕ) (hm : ∀ L, 0 < m L)
    (hg : Tendsto m atTop atTop) (abstain : Bool) :
    exponent (fun L => voteRisk g L (m L) abstain) (oracleVote g) := by
  sorry

theorem growing_mean_exponent (g : Model) (m : ℕ → ℕ) (hm : ∀ L, 0 < m L)
    (hg : Tendsto m atTop atTop) {eta : ℝ} (he0 : 0 < eta) (he1 : eta < 1/2) :
    exponent (fun L => meanRisk g L (m L) eta) (oracleMean g) := by
  sorry

theorem calibrated_exponent (g : Model) {m : ℕ} (hm : 0 < m) {eta : ℝ} (he0 : 0 < eta) :
    exponent (fun L => calibratedRisk g L m eta) (compressedExponent g eta m) ∧
    (-Real.log (sInf ((meanMoment g eta m) '' Set.Ici 0))) ≤ compressedExponent g eta m ∧
    (∀ abstain : Bool, let r := voteProb g m abstain .ab
      let q := voteProb g m abstain .ac
      -Real.log (1-r-q+2*Real.sqrt (r*q)) ≤ compressedExponent g eta m) := by
  sorry

theorem one_site_comparison (g : Model) {eta : ℝ} (he0 : 0 < eta) :
    let c := fullExponent g 1
    let r := voteProb g 1 false .ab
    let q := voteProb g 1 false .ac
    -Real.log (1-r-q+2*Real.sqrt (r*q)) < c ∧
      exponent (fun L => voteRisk g L 1 true) c ∧
      exponent (fun L => meanRisk g L 1 eta) c ∧
      exponent (fun L => calibratedRisk g L 1 eta) c := by
  sorry

end NoisySummaryTriples
