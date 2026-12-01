import FourCycleCalibration.FullCollisionDefs
import FourCycleCalibration.Triangle

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FourCycleCalibration

theorem star_normalization (p : Leaf → ℝ) :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      quartetStarLaw p s₀ s₁ s₂ s₃) = 1 := by
  norm_num [quartetStarLaw, cfnKernel, Fin.sum_univ_succ] <;> ring

/-- Direct finite-state factorization; it does not assert a new Fourier invariant. -/
theorem triangle_star_difference (a b c e g : ℝ) (p : Leaf → ℝ)
    (s₀ s₁ s₂ s₃ : Bit) :
    triangleLaw a b c e g p s₀ s₁ s₂ s₃ -
      quartetStarLaw (triangleStarPendants a b c e g p) s₀ s₁ s₂ s₃ =
    (p 0*p 1/16)*(a-e^2*triangleU a b c g*triangleV a b c g)*
      bitSign s₀*bitSign s₁*(1+p 2*p 3*bitSign s₂*bitSign s₃) := by
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;>
    norm_num [triangleLaw, quartetStarLaw, triangleStarPendants, triangleU,
      triangleV, cfnKernel, bitSign, Fin.sum_univ_succ] <;> ring

theorem triangle_star_criterion (a b c e g : ℝ) (p : Leaf → ℝ)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp23 : 0 ≤ p 2*p 3) :
    triangleLaw a b c e g p = quartetStarLaw (triangleStarPendants a b c e g p) ↔
      a=e^2*triangleU a b c g*triangleV a b c g := by
  constructor
  · intro h
    have h₀ := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
    have hd := triangle_star_difference a b c e g p 0 0 0 0
    rw [h₀,sub_self] at hd
    have hz : (p 0*p 1/16)*(a-e^2*triangleU a b c g*triangleV a b c g)*
        (1+p 2*p 3) = 0 := by
      simpa only [bitSign, if_pos rfl, mul_one] using hd.symm
    have hhead : 0 < p 0*p 1/16 := by positivity
    have htail : 0 < 1+p 2*p 3 := by linarith
    have hz₁ := (mul_eq_zero.mp hz).resolve_right htail.ne'
    have hz₂ := (mul_eq_zero.mp hz₁).resolve_left hhead.ne'
    exact sub_eq_zero.mp hz₂
  · intro h
    funext s₀ s₁ s₂ s₃
    have hd := triangle_star_difference a b c e g p s₀ s₁ s₂ s₃
    have hz : a-e^2*triangleU a b c g*triangleV a b c g = 0 := sub_eq_zero.mpr h
    simp only [hz,mul_zero,zero_mul] at hd
    exact sub_eq_zero.mp hd

private theorem scale_bounds (α : Leaf → ℝ) (hα : ∀ i, 0 < α i ∧ α i < 1) :
    0 < positiveStarScale α ∧ positiveStarScale α < 1 ∧
      α 0 < positiveStarScale α ∧ α 1 < positiveStarScale α := by
  have hm : max (α 0) (α 1) < 1 := max_lt (hα 0).2 (hα 1).2
  have h0 := le_max_left (α 0) (α 1)
  have h1 := le_max_right (α 0) (α 1)
  have hp := (hα 0).1
  unfold positiveStarScale
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private theorem family_edge_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (0 < t^2 ∧ t^2 < 1) ∧
    (0 < positiveStarR t ∧ positiveStarR t < 1) ∧
    (0 < positiveStarE t ∧ positiveStarE t < 1) := by
  have hminus : 0 < 1-t := sub_pos.mpr ht'
  have hsquare : 0 < (1-t)^2 := pow_pos hminus 2
  have hplus : 0 < (1+t)^2 := by positivity
  have hden : 0 < 2*(1+t^2) := by positivity
  refine ⟨⟨pow_pos ht 2,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith [mul_pos ht hminus]
  · exact div_pos hplus hden
  · unfold positiveStarR
    apply (div_lt_one hden).mpr
    nlinarith
  · unfold positiveStarE
    exact div_pos (by positivity) hplus
  · unfold positiveStarE
    apply (div_lt_one hplus).mpr
    nlinarith

private theorem family_balance {t : ℝ} (ht : 0 < t) :
    positiveStarE t*triangleU (t^2) (positiveStarR t) (positiveStarR t) (1/2) = t ∧
    positiveStarE t*triangleV (t^2) (positiveStarR t) (positiveStarR t) (1/2) = t := by
  have hplus : (1+t)^2 ≠ 0 := ne_of_gt (by positivity)
  have hden : 1+t^2 ≠ 0 := ne_of_gt (by positivity)
  constructor <;> simp only [positiveStarE,positiveStarR,triangleU,triangleV] <;>
    field_simp [hplus,hden] <;> ring

private theorem swapped_pendants_bounds (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) :
    ∀ i, 0 < swapMiddlePendants α i ∧ swapMiddlePendants α i < 1 := by
  intro i
  fin_cases i
  · exact hα 0
  · exact hα 2
  · exact hα 1
  · exact hα 3

theorem positive_star_parameter_bounds (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (i : Fin 10) :
    0 < positiveStarParameters α i ∧ positiveStarParameters α i < 1 := by
  obtain ⟨ht,ht',h0,h1⟩ := scale_bounds α hα
  obtain ⟨ha,hr,he⟩ := family_edge_bounds ht ht'
  have hp0 : 0 < α 0/positiveStarScale α ∧ α 0/positiveStarScale α < 1 :=
    ⟨div_pos (hα 0).1 ht, (div_lt_one ht).mpr h0⟩
  have hp1 : 0 < α 1/positiveStarScale α ∧ α 1/positiveStarScale α < 1 :=
    ⟨div_pos (hα 1).1 ht, (div_lt_one ht).mpr h1⟩
  fin_cases i
  · exact ha
  · exact hr
  · exact he
  · norm_num [positiveStarParameters]
  · exact hp0
  · exact hp1
  · exact hα 2
  · exact hα 3
  · exact ⟨ht,ht'⟩
  · exact ⟨ht,ht'⟩

theorem positive_star_triangle_equals_star (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) :
    positiveStarTriangleLaw α = quartetStarLaw α := by
  let t := positiveStarScale α
  let p := positiveStarPendants t α
  have ht : 0 < t := (scale_bounds α hα).1
  obtain ⟨hU,hV⟩ := family_balance ht
  have hbal : t^2 = (positiveStarE t)^2*
      triangleU (t^2) (positiveStarR t) (positiveStarR t) (1/2)*
      triangleV (t^2) (positiveStarR t) (positiveStarR t) (1/2) := by
    calc
      t^2 = (positiveStarE t*triangleU (t^2) (positiveStarR t) (positiveStarR t) (1/2))*
          (positiveStarE t*triangleV (t^2) (positiveStarR t) (positiveStarR t) (1/2)) := by
        rw [hU,hV] <;> ring
      _ = _ := by ring
  have hp0 : 0 < p 0 := div_pos (hα 0).1 ht
  have hp1 : 0 < p 1 := div_pos (hα 1).1 ht
  have hp23 : 0 ≤ p 2*p 3 := mul_nonneg (hα 2).1.le (hα 3).1.le
  have h := (triangle_star_criterion (t^2) (positiveStarR t) (positiveStarR t)
    (positiveStarE t) (1/2) p hp0 hp1 hp23).mpr hbal
  have hpend : triangleStarPendants (t^2) (positiveStarR t) (positiveStarR t)
      (positiveStarE t) (1/2) p = α := by
    funext i
    fin_cases i
    · change (α 0/t)*positiveStarE t*
        triangleU (t^2) (positiveStarR t) (positiveStarR t) (1/2) = α 0
      rw [mul_assoc,hU]
      exact div_mul_cancel₀ _ ht.ne'
    · change (α 1/t)*positiveStarE t*
        triangleV (t^2) (positiveStarR t) (positiveStarR t) (1/2) = α 1
      rw [mul_assoc,hV]
      exact div_mul_cancel₀ _ ht.ne'
    · rfl
    · rfl
  rw [hpend] at h
  exact h

theorem star_law_swap_middle (α : Leaf → ℝ) :
    swapMiddleLaw (quartetStarLaw (swapMiddlePendants α)) = quartetStarLaw α := by
  funext s₀ s₁ s₂ s₃
  unfold swapMiddleLaw quartetStarLaw
  apply Finset.sum_congr rfl
  intro r _
  norm_num [swapMiddlePendants] <;> ring

theorem positive_star_swapped_parameters (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (i : Fin 10) :
    0 < positiveStarParameters (swapMiddlePendants α) i ∧
      positiveStarParameters (swapMiddlePendants α) i < 1 :=
  positive_star_parameter_bounds _ (swapped_pendants_bounds α hα) i

theorem positive_star_swapped_equals_star (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) :
    positiveStarSwappedLaw α = quartetStarLaw α := by
  unfold positiveStarSwappedLaw
  rw [positive_star_triangle_equals_star _ (swapped_pendants_bounds α hα),
    star_law_swap_middle]

theorem positive_star_law_collision (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) :
    positiveStarTriangleLaw α = positiveStarSwappedLaw α := by
  rw [positive_star_triangle_equals_star α hα,positive_star_swapped_equals_star α hα]

theorem full_collision_parameters_positive (i : Fin 8) :
    0 < fullCollisionParameters i ∧ fullCollisionParameters i < 1 := by
  fin_cases i <;> norm_num [fullCollisionParameters]

theorem full_collision_equals_star : fullCollisionLaw = fullCollisionStarLaw := by
  funext s₀ s₁ s₂ s₃
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;>
    norm_num [fullCollisionLaw, fullCollisionStarLaw, fullCollisionPendants,
      triangleLaw, quartetStarLaw, cfnKernel, Fin.sum_univ_succ]

theorem full_collision_swap_equality : fullCollisionLaw = fullCollisionSwappedLaw := by
  have hswap : swapMiddleLaw fullCollisionStarLaw = fullCollisionStarLaw := by
    have h := star_law_swap_middle (fun _ => (1/10 : ℝ))
    have hp : swapMiddlePendants (fun _ => (1/10 : ℝ)) = (fun _ => 1/10) := by
      funext i
      fin_cases i <;> rfl
    rw [hp] at h
    exact h
  unfold fullCollisionSwappedLaw
  rw [full_collision_equals_star,hswap]

theorem full_collision_normalized :
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      fullCollisionLaw s₀ s₁ s₂ s₃) = 1 ∧
    (∑ s₀ : Bit, ∑ s₁ : Bit, ∑ s₂ : Bit, ∑ s₃ : Bit,
      fullCollisionSwappedLaw s₀ s₁ s₂ s₃) = 1 := by
  rw [← full_collision_swap_equality,full_collision_equals_star]
  exact ⟨star_normalization _,star_normalization _⟩

theorem full_collision_positive (s₀ s₁ s₂ s₃ : Bit) :
    0 < fullCollisionLaw s₀ s₁ s₂ s₃ ∧
      0 < fullCollisionSwappedLaw s₀ s₁ s₂ s₃ := by
  rw [← full_collision_swap_equality,full_collision_equals_star]
  fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;>
    norm_num [fullCollisionStarLaw, quartetStarLaw, cfnKernel, Fin.sum_univ_succ]

theorem no_positive_star_full_law_decoder {Y : Type*} (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1)
    (f : (Bit → Bit → Bit → Bit → ℝ) → Y)
    {firstLabel secondLabel : Y} (hne : firstLabel ≠ secondLabel) :
    ¬ (f (positiveStarTriangleLaw α) = firstLabel ∧
      f (positiveStarSwappedLaw α) = secondLabel) := by
  rintro ⟨h₁,h₂⟩
  apply hne
  calc
    firstLabel = f (positiveStarTriangleLaw α) := h₁.symm
    _ = f (positiveStarSwappedLaw α) := congrArg f (positive_star_law_collision α hα)
    _ = secondLabel := h₂

theorem positive_star_alignment_likelihood (α : Leaf → ℝ)
    (hα : ∀ i, 0 < α i ∧ α i < 1) (k : ℕ) (data : Fin k → Leaf → Bit) :
    alignmentLikelihood (positiveStarTriangleLaw α) data =
      alignmentLikelihood (positiveStarSwappedLaw α) data := by
  rw [positive_star_law_collision α hα]

theorem full_collision_alignment_likelihood (k : ℕ) (data : Fin k → Leaf → Bit) :
    alignmentLikelihood fullCollisionLaw data =
      alignmentLikelihood fullCollisionSwappedLaw data := by
  rw [full_collision_swap_equality]

/-- For any finite common outcome law, distinct correct labels have disjoint
    success events. This includes finite iid alignment spaces. -/
theorem two_label_success_bound {Ω Y : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hsum : ∑ ω, μ ω = 1)
    (f : Ω → Y) {firstLabel secondLabel : Y} (hne : firstLabel ≠ secondLabel) :
    finiteRisk μ (fun ω => f ω = firstLabel) +
      finiteRisk μ (fun ω => f ω = secondLabel) ≤ 1 := by
  classical
  unfold finiteRisk
  rw [← Finset.sum_add_distrib,← hsum]
  apply Finset.sum_le_sum
  intro ω _
  by_cases h₁ : f ω = firstLabel
  · have h₂ : ¬ f ω = secondLabel := by
      intro h₂
      exact hne (h₁.symm.trans h₂)
    simp only [if_pos h₁,if_neg h₂,add_zero,le_refl]
  · by_cases h₂ : f ω = secondLabel
    · simp only [if_neg h₁,if_pos h₂,zero_add,le_refl]
    · simp only [if_neg h₁,if_neg h₂,add_zero]
      exact hμ ω

theorem two_label_error_lower_bound {Ω Y : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hsum : ∑ ω, μ ω = 1)
    (f : Ω → Y) {firstLabel secondLabel : Y} (hne : firstLabel ≠ secondLabel) :
    (1/2 : ℝ) ≤ max (1-finiteRisk μ (fun ω => f ω = firstLabel))
      (1-finiteRisk μ (fun ω => f ω = secondLabel)) := by
  have hs := two_label_success_bound μ hμ hsum f hne
  have h₁ := le_max_left (1-finiteRisk μ (fun ω => f ω = firstLabel))
    (1-finiteRisk μ (fun ω => f ω = secondLabel))
  have h₂ := le_max_right (1-finiteRisk μ (fun ω => f ω = firstLabel))
    (1-finiteRisk μ (fun ω => f ω = secondLabel))
  linarith

end FourCycleCalibration
