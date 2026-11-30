import PathAttachment.Routing

noncomputable section

namespace PathAttachment

/-! A weighted, positive-length ranked ladder realizing every strictly
positive source law. All arcs and parental probabilities are explicit. -/

def routePrefix (w : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, w i

theorem routePrefix_succ (w : ℕ → ℝ) (m : ℕ) :
    routePrefix w (m + 1) = routePrefix w m + w m := by
  exact Finset.sum_range_succ _ _

theorem routePrefix_pos (k : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i < k, 0 < w i) (m : ℕ) (hm₀ : 0 < m) (hm₁ : m ≤ k) :
    0 < routePrefix w m := by
  unfold routePrefix
  apply Finset.sum_pos
  · intro i hi
    exact hw i (by have := Finset.mem_range.mp hi; omega)
  · exact ⟨0, Finset.mem_range.mpr hm₀⟩

def prefixDistribution (w : ℕ → ℝ) (m i : ℕ) : ℝ :=
  if i < m then w i / routePrefix w m else 0

theorem prefixDistribution_one (w : ℕ → ℝ) (hw : w 0 ≠ 0) (i : ℕ) :
    prefixDistribution w 1 i = if i = 0 then 1 else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [prefixDistribution, routePrefix, hw]
  · have : ¬ i < 1 := by omega
    simp [prefixDistribution, hi, this]

theorem prefix_mixture (w : ℕ → ℝ) (m i : ℕ)
    (hprev : routePrefix w m ≠ 0) (hnext : routePrefix w (m + 1) ≠ 0) :
    (routePrefix w m / routePrefix w (m + 1)) * prefixDistribution w m i +
      (1 - routePrefix w m / routePrefix w (m + 1)) *
        (if i = m then 1 else 0) = prefixDistribution w (m + 1) i := by
  have hs := routePrefix_succ w m
  by_cases hi : i < m
  · have hni : i ≠ m := by omega
    have hin : i < m + 1 := by omega
    simp only [prefixDistribution, if_pos hi, if_pos hin, if_neg hni, mul_zero, add_zero]
    field_simp [hprev, hnext]
  · by_cases heq : i = m
    · subst i
      simp only [prefixDistribution, lt_self_iff_false, ↓reduceIte,
        Nat.lt_succ_self, mul_zero, zero_add, mul_one]
      field_simp [hnext]
      linarith
    · have hin : ¬ i < m + 1 := by omega
      simp [prefixDistribution, hi, heq, hin]

def ladderEpsilon (k : ℕ) (c : ℝ) : ℝ := c / (k + 1 : ℕ)

def ladderHeight (k : ℕ) (c : ℝ) (v : ℕ) : ℝ :=
  if v < k then 0 else ladderEpsilon k c * (v - k + 2 : ℕ)

theorem ladderEpsilon_pos (k : ℕ) (c : ℝ) (hc : 0 < c) :
    0 < ladderEpsilon k c := by
  unfold ladderEpsilon
  positivity

theorem ladderHeight_increases {k u v : ℕ} (c : ℝ) (hc : 0 < c)
    (h : ladderNatArc k u v) : ladderHeight k c u < ladderHeight k c v := by
  have heps := ladderEpsilon_pos k c hc
  rcases h with h | h
  · have hv : ¬ v < k := by omega
    rw [ladderHeight, if_pos h.1, ladderHeight, if_neg hv]
    apply mul_pos heps
    positivity
  · have hu : ¬ u < k := by omega
    have hv : ¬ v < k := by omega
    have hn : u - k + 2 < v - k + 2 := by omega
    rw [ladderHeight, if_neg hu, ladderHeight, if_neg hv]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hn) heps

theorem ladderHeight_sink (k : ℕ) (hk : 0 < k) (c : ℝ) :
    ladderHeight k c (2 * k - 1) = c := by
  have hn : ¬ 2 * k - 1 < k := by omega
  have hid : 2 * k - 1 - k + 2 = k + 1 := by omega
  rw [ladderHeight, if_neg hn, hid]
  exact div_mul_cancel₀ c (by positivity)

def ladderProgram (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (v : Fin (2 * k)) : RankedStep v :=
  if hsrc : v.val < k then .source
  else if hhyb : v.val + 1 < 2 * k then
    let p : Fin (2 * k) := ⟨if v.val = k then 0 else v.val - 1, by
      split_ifs <;> have := v.isLt <;> omega⟩
    let q : Fin (2 * k) := ⟨v.val - k + 1, by have := v.isLt; omega⟩
    .mix p q (by dsimp [p]; split_ifs <;> omega) (by dsimp [q]; omega)
      (ladderHeight k c v.val - ladderHeight k c p.val)
      (ladderHeight k c v.val - ladderHeight k c q.val)
      (routePrefix w q.val / routePrefix w (q.val + 1))
  else
    let p : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
    .pass p (by have := v.isLt; dsimp [p]; omega)
      (ladderHeight k c v.val - ladderHeight k c p.val)

theorem ladder_program_arc (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (u v : Fin (2 * k)) :
    dagArc (ladderProgram k hk w c) u v ↔ ladderArc k u v := by
  have hv := v.isLt
  by_cases hsrc : v.val < k
  · simp only [dagArc, ladderProgram, hsrc, ↓reduceDIte, ladderArc]
    exact (iff_false_intro (ladder_source_predecessors hsrc)).symm
  · by_cases hhyb : v.val + 1 < 2 * k
    · by_cases heq : v.val = k
      · have hk₂ : 2 ≤ k := by omega
        simp only [dagArc, ladderProgram, hsrc, hhyb, ↓reduceDIte, heq,
          ↓reduceIte, Fin.ext_iff, Nat.sub_self, Nat.zero_add, ladderArc]
        exact (ladder_first_predecessors hk₂).symm
      · have hvgt : k < v.val := by omega
        simp only [dagArc, ladderProgram, hsrc, hhyb, ↓reduceDIte, heq,
          ↓reduceIte, Fin.ext_iff, ladderArc]
        rw [ladder_later_predecessors hvgt hhyb]
        exact or_comm
    · have heq : v.val = 2 * k - 1 := by omega
      simp only [dagArc, ladderProgram, hsrc, hhyb, ↓reduceDIte, Fin.ext_iff, ladderArc]
      rw [heq, ladder_sink_predecessors hk]

theorem ladder_program_source (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (v : Fin (2 * k)) :
    ladderRole k v = .source ↔ dagSource (ladderProgram k hk w c) v := by
  unfold ladderRole dagSource ladderProgram
  split_ifs <;> simp

theorem ladder_program_binary (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ) :
    BinaryDegrees (dagArc (ladderProgram k hk w c)) (ladderRole k) := by
  have heq : dagArc (ladderProgram k hk w c) = ladderArc k := by
    funext u v
    exact propext (ladder_program_arc k hk w c u v)
  rw [heq]
  exact ladder_binary_degrees k hk

theorem ladder_program_valid (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (hw : ∀ i < k, 0 < w i) (hc : 0 < c) :
    ∀ v, (ladderProgram k hk w c v).Valid := by
  intro v
  have hv := v.isLt
  by_cases hsrc : v.val < k
  · simp [ladderProgram, hsrc, RankedStep.Valid]
  · by_cases hhyb : v.val + 1 < 2 * k
    · let p : Fin (2 * k) := ⟨if v.val = k then 0 else v.val - 1, by
        split_ifs <;> omega⟩
      let q : Fin (2 * k) := ⟨v.val - k + 1, by omega⟩
      have hq₀ : 0 < q.val := by dsimp [q]; omega
      have hq₁ : q.val < k := by dsimp [q]; omega
      have hpq : p ≠ q := by
        intro he
        have hh := congrArg Fin.val he
        dsimp [p, q] at hh
        split_ifs at hh <;> omega
      have hpa : ladderNatArc k p.val v.val := by
        apply (ladder_program_arc k hk w c p v).mp
        simp [dagArc, ladderProgram, hsrc, hhyb, p, q]
      have hqa : ladderNatArc k q.val v.val := by
        apply (ladder_program_arc k hk w c q v).mp
        simp [dagArc, ladderProgram, hsrc, hhyb, p, q]
      have hprev := routePrefix_pos k w hw q.val hq₀ (by omega)
      have hnext := routePrefix_pos k w hw (q.val + 1) (by omega) (by omega)
      have hwq := hw q.val hq₁
      have hsum := routePrefix_succ w q.val
      have hg₀ : 0 < routePrefix w q.val / routePrefix w (q.val + 1) :=
        div_pos hprev hnext
      have hg₁ : routePrefix w q.val / routePrefix w (q.val + 1) < 1 := by
        apply (div_lt_one hnext).2
        linarith
      simp only [ladderProgram, hsrc, hhyb, ↓reduceDIte, RankedStep.Valid]
      exact ⟨hpq, sub_pos.mpr (ladderHeight_increases c hc hpa),
        sub_pos.mpr (ladderHeight_increases c hc hqa), hg₀, hg₁⟩
    · let p : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
      have hpa : ladderNatArc k p.val v.val := by
        apply (ladder_program_arc k hk w c p v).mp
        simp [dagArc, ladderProgram, hsrc, hhyb, p]
      simp only [ladderProgram, hsrc, hhyb, ↓reduceDIte, RankedStep.Valid]
      exact sub_pos.mpr (ladderHeight_increases c hc hpa)

def stepMean {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (M : Fin N → ℝ) (v : Fin N) : ℝ :=
  match P v with
  | .source => 0
  | .pass p _ len => len + M p
  | .mix p q _ _ lenP lenQ gamma => gamma * (lenP + M p) + (1 - gamma) * (lenQ + M q)

def stepMass {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (F : Fin N → ℝ) (s v : Fin N) : ℝ :=
  match P v with
  | .source => if s = v then 1 else 0
  | .pass p _ _ => F p
  | .mix p q _ _ _ _ gamma => gamma * F p + (1 - gamma) * F q

theorem dag_mean_unique {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (M : Fin N → ℝ)
    (hM : ∀ v, stepMean P M v = M v) (v : Fin N) :
    (dagRoute P v).meanLength = M v := by
  generalize hv : v.val = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have he := hM v
    cases hs : P v with
    | source => simpa [stepMean, hs, dagRoute, Route.meanLength] using he
    | pass p hp len =>
      rw [dagRoute, hs]
      change len + (dagRoute P p).meanLength = M v
      rw [ih p.val (by omega) p rfl]
      simpa [stepMean, hs] using he
    | mix p q hp hq lenP lenQ gamma =>
      rw [dagRoute, hs]
      change gamma * (lenP + (dagRoute P p).meanLength) +
        (1 - gamma) * (lenQ + (dagRoute P q).meanLength) = M v
      rw [ih p.val (by omega) p rfl, ih q.val (by omega) q rfl]
      simpa [stepMean, hs] using he

theorem dag_mass_unique {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (F : Fin N → ℝ) (s : Fin N) (hF : ∀ v, stepMass P F s v = F v)
    (v : Fin N) : (dagRoute P v).mass s = F v := by
  classical
  generalize hv : v.val = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have he := hF v
    cases hs : P v with
    | source => simpa [stepMass, hs, dagRoute, Route.mass] using he
    | pass p hp len =>
      rw [dagRoute, hs]
      change (dagRoute P p).mass s = F v
      rw [ih p.val (by omega) p rfl]
      simpa [stepMass, hs] using he
    | mix p q hp hq lenP lenQ gamma =>
      rw [dagRoute, hs]
      change gamma * (dagRoute P p).mass s + (1 - gamma) * (dagRoute P q).mass s = F v
      rw [ih p.val (by omega) p rfl, ih q.val (by omega) q rfl]
      simpa [stepMass, hs] using he

theorem ladder_program_mean (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (v : Fin (2 * k)) :
    (dagRoute (ladderProgram k hk w c) v).meanLength = ladderHeight k c v.val := by
  apply dag_mean_unique
  intro u
  by_cases hsrc : u.val < k
  · simp [stepMean, ladderProgram, hsrc, ladderHeight]
  · by_cases hhyb : u.val + 1 < 2 * k
    · simp only [stepMean, ladderProgram, hsrc, hhyb, ↓reduceDIte]
      ring
    · simp only [stepMean, ladderProgram, hsrc, hhyb, ↓reduceDIte]
      ring

def ladderDistribution (k : ℕ) (w : ℕ → ℝ) (v i : ℕ) : ℝ :=
  if v < k then (if i = v then 1 else 0)
  else if v + 1 < 2 * k then prefixDistribution w (v - k + 2) i
  else prefixDistribution w k i

theorem ladder_distribution_source {k v : ℕ} (w : ℕ → ℝ) (i : ℕ) (hv : v < k) :
    ladderDistribution k w v i = if i = v then 1 else 0 := by
  simp [ladderDistribution, hv]

theorem ladder_distribution_step (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (hw : ∀ i < k, 0 < w i) (s v : Fin (2 * k)) :
    stepMass (ladderProgram k hk w c)
      (fun u => ladderDistribution k w u.val s.val) s v =
      ladderDistribution k w v.val s.val := by
  have hv := v.isLt
  have hw₀ : w 0 ≠ 0 := ne_of_gt (hw 0 hk)
  by_cases hsrc : v.val < k
  · simp [stepMass, ladderProgram, hsrc, ladderDistribution, Fin.ext_iff]
  · by_cases hhyb : v.val + 1 < 2 * k
    · by_cases heq : v.val = k
      · have hk₂ : 2 ≤ k := by omega
        have hkh : k + 1 < 2 * k := by omega
        have hzero : ladderDistribution k w 0 s.val = prefixDistribution w 1 s.val := by
          rw [ladder_distribution_source w s.val hk, prefixDistribution_one w hw₀]
        have hone : ladderDistribution k w 1 s.val = if s.val = 1 then 1 else 0 :=
          ladder_distribution_source w s.val (by omega)
        have hcur : ladderDistribution k w k s.val = prefixDistribution w 2 s.val := by
          simp [ladderDistribution, hkh]
        simp only [stepMass, ladderProgram, hsrc, hhyb, ↓reduceDIte, heq,
          ↓reduceIte, Nat.sub_self, Nat.zero_add]
        change (routePrefix w 1 / routePrefix w 2) * ladderDistribution k w 0 s.val +
          (1 - routePrefix w 1 / routePrefix w 2) * ladderDistribution k w 1 s.val =
          ladderDistribution k w k s.val
        rw [hzero, hone, hcur]
        exact prefix_mixture w 1 s.val
          (ne_of_gt (routePrefix_pos k w hw 1 (by omega) (by omega)))
          (ne_of_gt (routePrefix_pos k w hw 2 (by omega) hk₂))
      · let q := v.val - k + 1
        have hq₀ : 0 < q := by dsimp [q]; omega
        have hq₁ : q < k := by dsimp [q]; omega
        have hp₀ : ¬ v.val - 1 < k := by omega
        have hp₁ : v.val - 1 + 1 < 2 * k := by omega
        have hidx : v.val - 1 - k + 2 = q := by dsimp [q]; omega
        have hidx' : v.val - k + 2 = q + 1 := by dsimp [q]; omega
        have hprev : ladderDistribution k w (v.val - 1) s.val =
            prefixDistribution w q s.val := by
          simp [ladderDistribution, hp₀, hp₁, hidx]
        have hnew : ladderDistribution k w q s.val = if s.val = q then 1 else 0 :=
          ladder_distribution_source w s.val hq₁
        have hcur : ladderDistribution k w v.val s.val =
            prefixDistribution w (q + 1) s.val := by
          simp [ladderDistribution, hsrc, hhyb, hidx']
        simp only [stepMass, ladderProgram, hsrc, hhyb, ↓reduceDIte, heq, ↓reduceIte]
        change (routePrefix w q / routePrefix w (q + 1)) *
            ladderDistribution k w (v.val - 1) s.val +
          (1 - routePrefix w q / routePrefix w (q + 1)) * ladderDistribution k w q s.val =
          ladderDistribution k w v.val s.val
        rw [hprev, hnew, hcur]
        exact prefix_mixture w q s.val
          (ne_of_gt (routePrefix_pos k w hw q hq₀ (by omega)))
          (ne_of_gt (routePrefix_pos k w hw (q + 1) (by omega) (by omega)))
    · have heq : v.val = 2 * k - 1 := by omega
      have hcur : ladderDistribution k w v.val s.val = prefixDistribution w k s.val := by
        simp [ladderDistribution, hsrc, hhyb]
      simp only [stepMass, ladderProgram, hsrc, hhyb, ↓reduceDIte]
      change ladderDistribution k w (2 * k - 2) s.val = ladderDistribution k w v.val s.val
      rw [hcur]
      by_cases hk₁ : k = 1
      · subst k
        simp only [show 2 * 1 - 2 = 0 by omega]
        rw [ladder_distribution_source w s.val (by omega), prefixDistribution_one w hw₀]
      · have hp₀ : ¬ 2 * k - 2 < k := by omega
        have hp₁ : 2 * k - 2 + 1 < 2 * k := by omega
        have hidx : 2 * k - 2 - k + 2 = k := by omega
        simp [ladderDistribution, hp₀, hp₁, hidx]

theorem ladder_program_mass (k : ℕ) (hk : 0 < k) (w : ℕ → ℝ) (c : ℝ)
    (hw : ∀ i < k, 0 < w i) (s v : Fin (2 * k)) :
    (dagRoute (ladderProgram k hk w c) v).mass s =
      ladderDistribution k w v.val s.val := by
  apply dag_mass_unique
  intro u
  exact ladder_distribution_step k hk w c hw s u

def ladderSink (k : ℕ) (hk : 0 < k) : Fin (2 * k) := ⟨2 * k - 1, by omega⟩

/-- The literal ranked ladder has the prescribed independent-parent source
law and the same total off-backbone length c on average. Each edge length is
a strict positive difference of a node potential; therefore every complete
source-to-sink route in fact has total length c. -/
theorem weighted_ladder_realization (k : ℕ) (hk : 0 < k)
    (w : ℕ → ℝ) (c : ℝ) (hw : ∀ i < k, 0 < w i)
    (htotal : routePrefix w k = 1) (hc : 0 < c) :
    (∀ v, (ladderProgram k hk w c v).Valid) ∧
    BinaryDegrees (dagArc (ladderProgram k hk w c)) (ladderRole k) ∧
    roleCount (ladderRole k) .source = k ∧
    roleCount (ladderRole k) .hybrid = k - 1 ∧
    roleCount (ladderRole k) .sink = 1 ∧
    (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).meanLength = c ∧
    ∀ s, (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).mass s =
      if s.val < k then w s.val else 0 := by
  refine ⟨ladder_program_valid k hk w c hw hc, ladder_program_binary k hk w c,
    ladder_source_count k, ladder_reticulation_count k hk,
    ladder_sink_count k hk, ?_, ?_⟩
  · rw [ladder_program_mean]
    exact ladderHeight_sink k hk c
  · intro s
    rw [ladder_program_mass k hk w c hw]
    have hsrc : ¬ (ladderSink k hk).val < k := by dsimp [ladderSink]; omega
    have hhyb : ¬ (ladderSink k hk).val + 1 < 2 * k := by dsimp [ladderSink]; omega
    simp [ladderDistribution, hsrc, hhyb, prefixDistribution, htotal]

def Route.AllLengths {ι : Type*} : Route ι → ℝ → Prop
  | .source _, c => c = 0
  | .pass len r, c => r.AllLengths (c - len)
  | .mix _ r s, c => r.AllLengths c ∧ s.AllLengths c

def stepLengths {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (H : Fin N → ℝ) (v : Fin N) : Prop :=
  match P v with
  | .source => H v = 0
  | .pass p _ len => H v - len = H p
  | .mix p q _ _ lenP lenQ _ => H v - lenP = H p ∧ H v - lenQ = H q

theorem dag_all_lengths {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (H : Fin N → ℝ) (hH : ∀ v, stepLengths P H v) (v : Fin N) :
    (dagRoute P v).AllLengths (H v) := by
  generalize hv : v.val = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have he := hH v
    cases hs : P v with
    | source => simpa [stepLengths, hs, dagRoute, Route.AllLengths] using he
    | pass p hp len =>
      have hh : H v - len = H p := by simpa [stepLengths, hs] using he
      rw [dagRoute, hs]
      change (dagRoute P p).AllLengths (H v - len)
      rw [hh]
      exact ih p.val (by omega) p rfl
    | mix p q hp hq lenP lenQ gamma =>
      have hh : H v - lenP = H p ∧ H v - lenQ = H q := by
        simpa [stepLengths, hs] using he
      rw [dagRoute, hs]
      change (dagRoute P p).AllLengths (H v - lenP) ∧
        (dagRoute P q).AllLengths (H v - lenQ)
      rw [hh.1, hh.2]
      exact ⟨ih p.val (by omega) p rfl, ih q.val (by omega) q rfl⟩

theorem weighted_ladder_constant_length (k : ℕ) (hk : 0 < k)
    (w : ℕ → ℝ) (c : ℝ) :
    (dagRoute (ladderProgram k hk w c) (ladderSink k hk)).AllLengths c := by
  have hlocal : ∀ v : Fin (2 * k),
      stepLengths (ladderProgram k hk w c) (fun u => ladderHeight k c u.val) v := by
    intro v
    by_cases hsrc : v.val < k
    · simp [stepLengths, ladderProgram, hsrc, ladderHeight]
    · by_cases hhyb : v.val + 1 < 2 * k
      · simp only [stepLengths, ladderProgram, hsrc, hhyb, ↓reduceDIte]
        constructor <;> ring
      · simp only [stepLengths, ladderProgram, hsrc, hhyb, ↓reduceDIte]
        ring
  have hh := dag_all_lengths (ladderProgram k hk w c)
    (fun u => ladderHeight k c u.val) hlocal (ladderSink k hk)
  simpa only [ladderSink, ladderHeight_sink k hk c] using hh

end PathAttachment

end
