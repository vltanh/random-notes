import GammaScaling.Main

open scoped BigOperators

namespace GammaScaling

theorem zero_category_blocks_stock {k : ℕ} (bexp : ℝ → ℤ) (hzero : bexp 0 = 0)
    (m : Fin k → ℝ) (threshold : ℤ) (hthreshold : threshold < 0)
    (hm : ∃ r, m r = 0) (hlive : survivingPull bexp m threshold) :
    ¬ stockPull bexp m threshold ∧ survivingPull bexp m threshold := by
  refine ⟨?_, hlive⟩
  intro stock
  obtain ⟨r, hr⟩ := hm
  have bad := stock r
  rw [hr, hzero] at bad
  omega

theorem positive_categories_same_rule {k : ℕ} [Nonempty (Fin k)] (bexp : ℝ → ℤ)
    (m : Fin k → ℝ) (threshold : ℤ) (hm : ∀ r, 0 < m r) :
    stockPull bexp m threshold ↔ survivingPull bexp m threshold := by
  constructor
  · intro stock
    exact ⟨⟨Classical.choice (inferInstance : Nonempty (Fin k)), hm _⟩,
      fun r _ => stock r⟩
  · intro positive r
    exact positive.2 r (hm r)

theorem zero_pruning_absorbs {a : ℕ} (p : Transition a)
    (v w : StateVector a) (hv : ∀ y, v y = 0) (x : Fin a) :
    evolve p v x = 0 ∧ evolve p v x * w x = 0 := by
  simp [evolve, hv]

theorem shift_preserves_decoded (v : ℝ) (e j : ℤ) :
    decode (decode v (-j)) (e + j) = decode v e := by
  -- Combine powers of two with zpow_add and cancel the shift.
  sorry

theorem positive_pruning_message {a : ℕ} (p : Transition a) (v : StateVector a)
    (x : Fin a) (hp : ∀ y, 0 < p x y) (hv : ∀ y, 0 ≤ v y)
    (hex : ∃ y, 0 < v y) : 0 < evolve p v x := by
  -- Sum nonnegative terms and use a witness with a strictly positive term.
  sorry

theorem centered_mixture_identity {k : ℕ} (w ell : Fin k → ℝ)
    (live : Finset (Fin k)) (hlive : live.Nonempty) (h : ℝ)
    (hw : ∀ r ∈ live, 0 < w r) :
    centeredMix w ell live h = exactMix w ell live := by
  -- Factor exp(-h) out of the finite positive sum, then use log_mul.
  sorry

end GammaScaling
