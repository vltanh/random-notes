import FourCycleCalibration.FullCollisionDefs

set_option autoImplicit false
open FourCycleCalibration

namespace FourCycleCalibrationChallenge

theorem kernel_nonnegative {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : Bit) :
    0 ≤ cfnKernel t x y := by
  sorry

theorem root_on_ab_identity (s t : ℝ) (x y : Bit) :
    (∑ r : Bit, (1/2 : ℝ)*cfnKernel s r x*cfnKernel t r y) =
      (1/2 : ℝ)*cfnKernel (s*t) y x := by
  sorry

theorem literal_normalization (a b c d g : ℝ) (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      mixtureLaw a b c d g p s₀ s₁ s₂ s₃) = 1 := by
  sorry

theorem literal_correlation_formulas (a b c d g : ℝ) (p : Leaf → ℝ) (i : Pair) :
    literalCorrelation a b c d g p i = correlations a b c d g p i := by
  sorry

theorem literal_product_formulas (a b c d g : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (literalCorrelation a b c d g p) i =
      pendantFactor p * ![X a b c d g,Y a b c d g,Z a b c d g] i := by
  sorry

theorem ordinary_tree_product_formula (a b c d : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (literalCorrelation a b c d 1 p) i =
      (pendantFactor p*a*c) * ![1,b^2,b^2] i := by
  sorry

theorem product_gap_identities (a b c d g : ℝ) :
    X a b c d g-Z a b c d g = g*a*c*(1-b^2) ∧
    Y a b c d g-Z a b c d g = (1-g)*b*d*(1-a^2) := by
  sorry

theorem positive_cycle_products {a b c d g : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hg' : g < 1) :
    0 < Z a b c d g ∧ Z a b c d g < X a b c d g ∧
      Z a b c d g < Y a b c d g := by
  sorry

theorem mixture_law_nonnegative {a b c d g : ℝ} (p : Leaf → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s₀ s₁ s₂ s₃ : Bit) : 0 ≤ mixtureLaw a b c d g p s₀ s₁ s₂ s₃ := by
  sorry

theorem gap_comparisons {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (lowerGap x y z < upperGap x y z ↔ max x y*z < (min x y)^2) ∧
    (upperGap x y z < lowerGap x y z ↔ (min x y)^2 < max x y*z) ∧
    (lowerGap x y z = upperGap x y z ↔ max x y*z = (min x y)^2) := by
  sorry

theorem complete_cycle_region {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    lowerGap x y z < upperGap x y z ↔ y*z < x^2 ∧ x*z < y^2 := by
  sorry

theorem sorted_distance_sums {x y z : ℝ}
    (hz : 0 < z) (hzx : z ≤ x) (hzy : z ≤ y) :
    -Real.log (max x y)/2 ≤ -Real.log (min x y)/2 ∧
      -Real.log (min x y)/2 ≤ -Real.log z/2 := by
  sorry

theorem scale_invariant_region {x y z k : ℝ} (hk : 0 < k) :
    ((k*y)*(k*z) < (k*x)^2 ∧ (k*x)*(k*z) < (k*y)^2) ↔
      (y*z < x^2 ∧ x*z < y^2) := by
  sorry

theorem symmetric_identities (q r g : ℝ) :
    X q q r r g = q*r*(g+(1-g)*q^2) ∧
    Y q q r r g = q*r*((1-g)+g*q^2) ∧
    Z q q r r g = q^3*r ∧
    (X q q r r g)^2-Y q q r r g*Z q q r r g =
      (q*r)^2*(1-q^2)*symmetricBoundary q g ∧
    Y q q r r g-X q q r r g = q*r*(1-2*g)*(1-q^2) := by
  sorry

theorem symmetric_phase {q r g : ℝ}
    (hq : 0 < q) (hq' : q < 1) (hr : 0 < r)
    (hg : 0 < g) (hg' : g ≤ 1/2) :
    (lowerGap (X q q r r g) (Y q q r r g) (Z q q r r g) <
       upperGap (X q q r r g) (Y q q r r g) (Z q q r r g) ↔
       0 < symmetricBoundary q g) ∧
    (upperGap (X q q r r g) (Y q q r r g) (Z q q r r g) <
       lowerGap (X q q r r g) (Y q q r r g) (Z q q r r g) ↔
       symmetricBoundary q g < 0) ∧
    (lowerGap (X q q r r g) (Y q q r r g) (Z q q r r g) =
       upperGap (X q q r r g) (Y q q r r g) (Z q q r r g) ↔
       symmetricBoundary q g = 0) := by
  sorry

theorem uniform_failure_family {q g : ℝ}
    (hq : 1/3 ≤ q) (hq' : q < 1) (hg : 0 < g) (hg' : g ≤ 1/8) :
    symmetricBoundary q g ≤ -31/576 := by
  sorry

theorem exact_wrong_tree_witness :
    X (1/2) (1/2) (1/2) (1/2) (1/10) = 13/160 ∧
    Y (1/2) (1/2) (1/2) (1/2) (1/10) = 37/160 ∧
    Z (1/2) (1/2) (1/2) (1/2) (1/10) = 10/160 ∧
    (13/160 : ℝ) < 37/160 ∧
    upperGap (13/160) (37/160) (10/160) <
      lowerGap (13/160) (37/160) (10/160) := by
  sorry

theorem source_cycle_call {x y z : ℝ}
    (h : lowerGap x y z < upperGap x y z) :
    sourceDecision x y z = .cycle := by
  sorry

theorem source_tree_call {x y z : ℝ}
    (h : upperGap x y z < lowerGap x y z) (hxy : x < y) :
    sourceDecision x y z = .treeY := by
  sorry

theorem source_treeX_call {x y z : ℝ}
    (h : upperGap x y z < lowerGap x y z) (hyx : y ≤ x) :
    sourceDecision x y z = .treeX := by
  sorry

theorem source_tie_call {x y z : ℝ}
    (h : lowerGap x y z = upperGap x y z) :
    sourceDecision x y z = .allThree := by
  sorry

theorem witness_algorithm_output :
    sourceDecision (13/160) (37/160) (10/160) = .treeY := by
  sorry

theorem bounded_product_error {a b A B η : ℝ}
    (hη : 0 ≤ η) (hb : |b| ≤ 1) (hA : |A| ≤ 1)
    (haA : |a-A| ≤ 2*η) (hbB : |b-B| ≤ 2*η) :
    |a*b-A*B| ≤ 4*η := by
  sorry

theorem correlation_error_from_hamming {h H η : ℝ} (he : |h-H| ≤ η) :
    |(1-2*h)-(1-2*H)| ≤ 2*η := by
  sorry

theorem pair_product_error {r R : Pair → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hr : ∀ i, |r i| ≤ 1) (hR : ∀ i, |R i| ≤ 1)
    (he : ∀ i, |r i-R i| ≤ 2*η) (i : Fin 3) :
    |pairProducts r i-pairProducts R i| ≤ 4*η := by
  sorry

theorem minimum_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |minimum3 x y z-minimum3 X Y Z| ≤ δ := by
  sorry

theorem middle_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |middle3 x y z-middle3 X Y Z| ≤ δ := by
  sorry

theorem cycle_gap_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |cycleGap x y z-cycleGap X Y Z| ≤ 2*δ := by
  sorry

theorem ordered_cycle_gap {x y z : ℝ} (hzx : z ≤ x) (hzy : z ≤ y) :
    cycleGap x y z = min x y-z := by
  sorry

theorem scaled_cycle_gap {x y z k : ℝ}
    (hk : 0 ≤ k) (hzx : z ≤ x) (hzy : z ≤ y) :
    cycleGap (k*x) (k*y) (k*z) = k*min (x-z) (y-z) := by
  sorry

theorem ordinary_tree_gap {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cycleGap k (k*t^2) (k*t^2) = 0 := by
  sorry

theorem repair_certificate {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η) :
    (cycleCertificate η x y z → 0 < cycleGap X Y Z) ∧
    (16*η < cycleGap X Y Z → cycleCertificate η x y z) ∧
    (cycleGap X Y Z = 0 → ¬cycleCertificate η x y z) := by
  sorry

theorem repair_excluded_pair {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η)
    (hgap : 8*η < min X Y-Z) : z < x ∧ z < y := by
  sorry

theorem repair_certified_pair {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η)
    (hgap : 8*η < min x y-z) : Z < X ∧ Z < Y := by
  sorry

theorem repair_tree_split {x y z X Y Z η : ℝ}
    (hx : |x-X| ≤ 4*η) (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η)
    (hgap : 8*η < X-max Y Z) : y < x ∧ z < x := by
  sorry

theorem finite_six_event_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) (F : Pair → Ω → Prop)
    (hcover : ∀ ω, E ω → ∃ i, F i ω) :
    finiteRisk μ E ≤ ∑ i : Pair, finiteRisk μ (F i) := by
  sorry

theorem concentration_transfer {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (observed : Ω → Pair → ℝ) (population : Pair → ℝ)
    (Failure : Ω → Prop) (k η : ℝ)
    (hgood : ∀ ω, (∀ i, |observed ω i-population i| ≤ η) → ¬Failure ω)
    (hHoeffding : ∀ i : Pair,
      finiteRisk μ (fun ω => η < |observed ω i-population i|) ≤
        2*Real.exp (-2*k*η^2)) :
    finiteRisk μ Failure ≤ 12*Real.exp (-2*k*η^2) := by
  sorry

theorem k3_character_lumping (w : Fin 4 → ℝ)
    (hw : w 0+w 1+w 2+w 3 = 1) (j : Fin 3) (x : DNABase) (b : Bit) :
    (∑ y : DNABase, if dnaProjection j y = b then k3Kernel w x y else 0) =
      cfnKernel (k3Fidelity w j) (dnaProjection j x) b := by
  sorry

theorem uniform_character_pushforward (j : Fin 3) (b : Bit) :
    (∑ x : DNABase, if dnaProjection j x = b then (1/4 : ℝ) else 0) = 1/2 := by
  sorry

theorem jc_as_k3 (ρ : ℝ) (x y : DNABase) :
    k3Kernel (jcWeights ρ) x y = jcKernel ρ x y := by
  sorry

theorem jc_character_fidelity (ρ : ℝ) (j : Fin 3) :
    k3Fidelity (jcWeights ρ) j = ρ := by
  sorry

theorem jc_kernel_composition (ρ σ : ℝ) (x y : DNABase) :
    (∑ z : DNABase, jcKernel ρ x z*jcKernel σ z y) = jcKernel (ρ*σ) x y := by
  sorry

theorem jc_kernel_mixture (ρ σ g : ℝ) (x y : DNABase) :
    g*jcKernel ρ x y+(1-g)*jcKernel σ x y =
      jcKernel (g*ρ+(1-g)*σ) x y := by
  sorry

theorem jc_mismatch_formula (ρ : ℝ) : jcMismatch ρ = 3*(1-ρ)/4 := by
  sorry

theorem jc_corrected_distance (ρ : ℝ) :
    jcDistance (jcMismatch ρ) = (3/2 : ℝ)*cfnDistance ρ := by
  sorry

theorem jc_distance_sum_products {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    jcDistance (jcMismatch ρ)+jcDistance (jcMismatch σ) =
      -(3/4 : ℝ)*Real.log (ρ*σ) := by
  sorry

theorem jc_gap_scaling (x y z : ℝ) :
    jcLowerGap x y z = (3/2 : ℝ)*lowerGap x y z ∧
      jcUpperGap x y z = (3/2 : ℝ)*upperGap x y z := by
  sorry

theorem jc_gap_comparisons (x y z : ℝ) :
    (jcLowerGap x y z < jcUpperGap x y z ↔ lowerGap x y z < upperGap x y z) ∧
    (jcUpperGap x y z < jcLowerGap x y z ↔ upperGap x y z < lowerGap x y z) ∧
    (jcLowerGap x y z = jcUpperGap x y z ↔ lowerGap x y z = upperGap x y z) := by
  sorry

theorem fourth_probability_identity (L : Bit → Bit → Bit → Bit → ℝ)
    (hL : (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      L s₀ s₁ s₂ s₃) = 1) : fourMoment L = 1-2*oddMass L := by
  sorry

theorem literal_fourth_formula (a b c d g : ℝ) (p : Leaf → ℝ) :
    fourMoment (mixtureLaw a b c d g p) = pendantFactor p*fourthCore a b c d g := by
  sorry

theorem fourth_gap_identities (a b c d g : ℝ) :
    fourthCore a b c d g-X a b c d g = (1-g)*b*d*(1-a^2) ∧
    fourthCore a b c d g-Y a b c d g = g*a*c*(1-b^2) ∧
    fourthCore a b c d g+Z a b c d g = X a b c d g+Y a b c d g := by
  sorry

theorem ordered_parity_gap {m x y z k : ℝ}
    (hk : 0 ≤ k) (hzx : z ≤ x) (hzy : z ≤ y) (hm : m+z=x+y) :
    parityScore (k*m) (k*x) (k*y) (k*z) = k*min (x-z) (y-z) := by
  sorry

theorem sunlet_parity_gap {a b c d g k : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1)
    (hc : 0 < c) (hd : 0 < d) (hg : 0 < g) (hg' : g < 1) (hk : 0 < k) :
    parityScore (k*fourthCore a b c d g)
      (k*X a b c d g) (k*Y a b c d g) (k*Z a b c d g) =
        k*min (g*a*c*(1-b^2)) ((1-g)*b*d*(1-a^2)) ∧
    0 < parityScore (k*fourthCore a b c d g)
      (k*X a b c d g) (k*Y a b c d g) (k*Z a b c d g) := by
  sorry

theorem matched_product_score_nonpositive {m x y z : ℝ}
    (hm : m=x ∨ m=y ∨ m=z) : parityScore m x y z ≤ 0 := by
  sorry

theorem maximum_error {x y z X Y Z δ : ℝ}
    (hx : |x-X| ≤ δ) (hy : |y-Y| ≤ δ) (hz : |z-Z| ≤ δ) :
    |maximum3 x y z-maximum3 X Y Z| ≤ δ := by
  sorry

theorem parity_score_error {m M x y z X Y Z η : ℝ}
    (hm : |m-M| ≤ 2*η) (hx : |x-X| ≤ 4*η)
    (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η) :
    |parityScore m x y z-parityScore M X Y Z| ≤ 6*η := by
  sorry

theorem parity_certificate {m M x y z X Y Z η : ℝ}
    (hm : |m-M| ≤ 2*η) (hx : |x-X| ≤ 4*η)
    (hy : |y-Y| ≤ 4*η) (hz : |z-Z| ≤ 4*η) :
    (parityCertificate η m x y z → 0 < parityScore M X Y Z) ∧
    (12*η < parityScore M X Y Z → parityCertificate η m x y z) ∧
    (parityScore M X Y Z ≤ 0 → ¬parityCertificate η m x y z) := by
  sorry

theorem finite_index_event_bound {I Ω : Type*} [Fintype I] [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (E : Ω → Prop) (F : I → Ω → Prop)
    (hcover : ∀ ω, E ω → ∃ i, F i ω) :
    finiteRisk μ E ≤ ∑ i : I, finiteRisk μ (F i) := by
  sorry

theorem parity_concentration_transfer {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (observed : Ω → Fin 7 → ℝ) (population : Fin 7 → ℝ)
    (Failure : Ω → Prop) (k η : ℝ)
    (hgood : ∀ ω, (∀ i, |observed ω i-population i| ≤ η) → ¬Failure ω)
    (hHoeffding : ∀ i : Fin 7,
      finiteRisk μ (fun ω => η < |observed ω i-population i|) ≤
        2*Real.exp (-2*k*η^2)) :
    finiteRisk μ Failure ≤ 14*Real.exp (-2*k*η^2) := by
  sorry

theorem triangle_literal_normalization (a b c e g : ℝ) (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      triangleLaw a b c e g p s₀ s₁ s₂ s₃) = 1 := by
  sorry

theorem triangle_law_nonnegative {a b c e g : ℝ} (p : Leaf → ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s₀ s₁ s₂ s₃ : Bit) : 0 ≤ triangleLaw a b c e g p s₀ s₁ s₂ s₃ := by
  sorry

theorem triangle_literal_correlations (a b c e g : ℝ) (p : Leaf → ℝ) (i : Pair) :
    lawCorrelation (triangleLaw a b c e g p) i = triangleCorrelations a b c e g p i := by
  sorry

theorem triangle_product_formulas (a b c e g : ℝ) (p : Leaf → ℝ) (i : Fin 3) :
    pairProducts (lawCorrelation (triangleLaw a b c e g p)) i =
      pendantFactor p * ![a,e^2*triangleU a b c g*triangleV a b c g,
        e^2*triangleU a b c g*triangleV a b c g] i := by
  sorry

theorem correlation_swap_middle (L : Bit → Bit → Bit → Bit → ℝ) (i : Pair) :
    lawCorrelation (swapMiddleLaw L) i = lawCorrelation L (swapMiddlePair i) := by
  sorry

theorem triangle_witness_correlations (i : Pair) :
    triangleWitnessCorrelations i = collisionCorrelations i := by
  sorry

theorem sunlet_witness_correlations (i : Pair) :
    sunletWitnessCorrelations i = collisionCorrelations i := by
  sorry

theorem pair_summary_collision : triangleWitnessCorrelations = sunletWitnessCorrelations := by
  sorry

theorem collision_products (i : Fin 3) :
    pairProducts triangleWitnessCorrelations i = ![(1/19600 : ℝ),1/784,1/784] i := by
  sorry

theorem collision_parameters_positive (i : Fin 10) :
    0 < collisionParameters i ∧ collisionParameters i < 1 := by
  sorry

theorem triangle_witness_law_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < triangleWitnessLaw s₀ s₁ s₂ s₃ := by
  sorry

theorem sunlet_witness_law_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < sunletWitnessLaw s₀ s₁ s₂ s₃ := by
  sorry

theorem collision_pair_marginals (i : Pair) (x y : Bit) :
    lawPairMarginal triangleWitnessLaw i x y =
      (1/2 : ℝ)*cfnKernel (collisionCorrelations i) x y ∧
    lawPairMarginal sunletWitnessLaw i x y =
      (1/2 : ℝ)*cfnKernel (collisionCorrelations i) x y := by
  sorry

theorem no_pair_summary_decoder {Y : Type*} (f : (Pair → ℝ) → Y)
    {triangleLabel cycleLabel : Y} (h : triangleLabel ≠ cycleLabel) :
    ¬ (f triangleWitnessCorrelations = triangleLabel ∧
      f sunletWitnessCorrelations = cycleLabel) := by
  sorry

theorem jc_pair_marginal_collision (i : Pair) (x y : DNABase) :
    (1/4 : ℝ)*jcKernel (triangleWitnessCorrelations i) x y =
      (1/4 : ℝ)*jcKernel (sunletWitnessCorrelations i) x y := by
  sorry

theorem triangle_fourth_moment (a b c e g : ℝ) (p : Leaf → ℝ) :
    fourMoment (triangleLaw a b c e g p) = pendantFactor p*a := by
  sorry

theorem triangle_fourth_is_cherry_product (a b c e g : ℝ) (p : Leaf → ℝ) :
    fourMoment (triangleLaw a b c e g p) =
      pairProducts (lawCorrelation (triangleLaw a b c e g p)) 0 := by
  sorry

theorem triangle_parity_score_nonpositive (a b c e g : ℝ) (p : Leaf → ℝ) :
    parityScore (fourMoment (triangleLaw a b c e g p))
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 0)
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 1)
      (pairProducts (lawCorrelation (triangleLaw a b c e g p)) 2) ≤ 0 := by
  sorry

theorem fourth_swap_middle (L : Bit → Bit → Bit → Bit → ℝ) :
    fourMoment (swapMiddleLaw L) = fourMoment L := by
  sorry

theorem collision_fourth_moments :
    fourMoment triangleWitnessLaw = 1/19600 ∧ fourMoment sunletWitnessLaw = 1/400 := by
  sorry

theorem collision_site_laws_differ : triangleWitnessLaw ≠ sunletWitnessLaw := by
  sorry

theorem star_normalization (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      quartetStarLaw p s₀ s₁ s₂ s₃) = 1 := by
  sorry

theorem triangle_star_difference (a b c e g : ℝ) (p : Leaf → ℝ)
    (s₀ s₁ s₂ s₃ : Bit) :
    triangleLaw a b c e g p s₀ s₁ s₂ s₃ -
      quartetStarLaw (triangleStarPendants a b c e g p) s₀ s₁ s₂ s₃ =
    (p 0*p 1/16)*(a-e^2*triangleU a b c g*triangleV a b c g)*
      bitSign s₀*bitSign s₁*(1+p 2*p 3*bitSign s₂*bitSign s₃) := by
  sorry

theorem triangle_star_criterion (a b c e g : ℝ) (p : Leaf → ℝ)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp23 : 0 ≤ p 2*p 3) :
    triangleLaw a b c e g p = quartetStarLaw (triangleStarPendants a b c e g p) ↔
      a=e^2*triangleU a b c g*triangleV a b c g := by
  sorry

theorem positive_star_parameter_bounds (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (i : Fin 10) :
    0 < positiveStarParameters α i ∧ positiveStarParameters α i < 1 := by
  sorry

theorem positive_star_triangle_equals_star (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) :
    positiveStarTriangleLaw α = quartetStarLaw α := by
  sorry

theorem star_law_swap_middle (α : Leaf → ℝ) :
    swapMiddleLaw (quartetStarLaw (swapMiddlePendants α)) = quartetStarLaw α := by
  sorry

theorem positive_star_swapped_parameters (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (i : Fin 10) :
    0 < positiveStarParameters (swapMiddlePendants α) i ∧
      positiveStarParameters (swapMiddlePendants α) i < 1 := by
  sorry

theorem positive_star_swapped_equals_star (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) :
    positiveStarSwappedLaw α = quartetStarLaw α := by
  sorry

theorem positive_star_law_collision (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) :
    positiveStarTriangleLaw α = positiveStarSwappedLaw α := by
  sorry

theorem full_collision_parameters_positive (i : Fin 8) :
    0 < fullCollisionParameters i ∧ fullCollisionParameters i < 1 := by
  sorry

theorem full_collision_equals_star : fullCollisionLaw = fullCollisionStarLaw := by
  sorry

theorem full_collision_swap_equality : fullCollisionLaw = fullCollisionSwappedLaw := by
  sorry

theorem full_collision_normalized :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      fullCollisionLaw s₀ s₁ s₂ s₃) = 1 ∧
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      fullCollisionSwappedLaw s₀ s₁ s₂ s₃) = 1 := by
  sorry

theorem full_collision_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < fullCollisionLaw s₀ s₁ s₂ s₃ ∧
      0 < fullCollisionSwappedLaw s₀ s₁ s₂ s₃ := by
  sorry

theorem no_positive_star_full_law_decoder {Y : Type*} (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1)
    (f : (Bit → Bit → Bit → Bit → ℝ) → Y)
    {firstLabel secondLabel : Y} (hne : firstLabel ≠ secondLabel) :
    ¬ (f (positiveStarTriangleLaw α) = firstLabel ∧
      f (positiveStarSwappedLaw α) = secondLabel) := by
  sorry

theorem positive_star_alignment_likelihood (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (k : ℕ) (data : Fin k → Leaf → Bit) :
    alignmentLikelihood (positiveStarTriangleLaw α) data =
      alignmentLikelihood (positiveStarSwappedLaw α) data := by
  sorry

theorem full_collision_alignment_likelihood (k : ℕ) (data : Fin k → Leaf → Bit) :
    alignmentLikelihood fullCollisionLaw data =
      alignmentLikelihood fullCollisionSwappedLaw data := by
  sorry

theorem two_label_success_bound {Ω Y : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hsum : ∑ ω, μ ω = 1)
    (f : Ω → Y) {firstLabel secondLabel : Y} (hne : firstLabel ≠ secondLabel) :
    finiteRisk μ (fun ω => f ω = firstLabel) +
      finiteRisk μ (fun ω => f ω = secondLabel) ≤ 1 := by
  sorry

theorem two_label_error_lower_bound {Ω Y : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hsum : ∑ ω, μ ω = 1)
    (f : Ω → Y) {firstLabel secondLabel : Y} (hne : firstLabel ≠ secondLabel) :
    (1/2 : ℝ) ≤ max (1-finiteRisk μ (fun ω => f ω = firstLabel))
      (1-finiteRisk μ (fun ω => f ω = secondLabel)) := by
  sorry

end FourCycleCalibrationChallenge
