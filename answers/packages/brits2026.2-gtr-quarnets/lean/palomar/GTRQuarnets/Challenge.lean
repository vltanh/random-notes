import GTRQuarnets

open GTRQuarnets

namespace GTRQuarnetsChallenge

theorem nonconstant_structure_coefficient {X : Type} [Fintype X] {d : ℕ}
    (hd : 2 ≤ d) (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (hpi : stationaryBasis pi phi) :
    ∃ i j k : Fin (d + 1), i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
      productMoment pi phi i j k ≠ 0 := by
  sorry

theorem active_trinet_fails_star {X : Type} [Fintype X] {d : ℕ}
    (hd : 2 ≤ d) (pi : X → ℝ) (phi : Fin (d + 1) → X → ℝ)
    (hpi : stationaryBasis pi phi) (f A B : Spectrum d)
    (hf0 : f 0 = 1)
    (hf : ∀ h : Fin (d + 1), h ≠ 0 → 0 < f h ∧ f h < 1)
    (hA : ∀ h : Fin (d + 1), 0 < A h) (hB : ∀ h : Fin (d + 1), 0 < B h)
    (hweight : A 0 + B 0 = 1) :
    ∃ i j k : Fin (d + 1), trinetCoefficient pi phi f A B i j k ≠
      productMoment pi phi i j k * parentLeft f A B i *
        parentRight f A B j * hybridArm f A B k := by
  sorry

theorem four_cycle_middle_strict (b c A B : ℝ)
    (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hc1 : c < 1)
    (hA : 0 < A) (hB : 0 < B) :
    let score := middleScores b c A B
    score.2.1 < score.1 ∧ score.2.1 < score.2.2 := by
  sorry

theorem double_triangle_exception_unique (r s k lambda : ℝ)
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) (hlambda : 0 < lambda) :
    ∀ ell ell' : ℝ, bridgeFactor r s k lambda ell = 1 →
      bridgeFactor r s k lambda ell' = 1 → ell = ell' := by
  sorry

end GTRQuarnetsChallenge
