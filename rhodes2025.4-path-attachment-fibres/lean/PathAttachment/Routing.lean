import PathAttachment.NetworkCount
import PathAttachment.Physical

noncomputable section

namespace PathAttachment

/-! Finite independent-parent routing, including explicit unfolding of an
arbitrary ranked finite network program. No distance-expectation formula or
normalization is assumed: both are derived from the routing recursion. -/

inductive Route (ι : Type*) where
  | source : ι → Route ι
  | pass : ℝ → Route ι → Route ι
  | mix : ℝ → Route ι → Route ι → Route ι

def Route.Valid {ι : Type*} : Route ι → Prop
  | .source _ => True
  | .pass len r => 0 < len ∧ r.Valid
  | .mix g r s => 0 < g ∧ g < 1 ∧ r.Valid ∧ s.Valid

noncomputable def Route.mass {ι : Type*} (r : Route ι) (i : ι) : ℝ := by
  classical
  exact match r with
  | .source j => if i = j then 1 else 0
  | .pass _ s => s.mass i
  | .mix g s t => g * s.mass i + (1 - g) * t.mass i

def Route.meanLength {ι : Type*} : Route ι → ℝ
  | .source _ => 0
  | .pass len r => len + r.meanLength
  | .mix g r s => g * r.meanLength + (1 - g) * s.meanLength

def Route.distance {ι : Type*} (z : ι → ℝ) (x : ℝ) : Route ι → ℝ
  | .source i => |z i - x|
  | .pass len r => len + r.distance z x
  | .mix g r s => g * r.distance z x + (1 - g) * s.distance z x

noncomputable def Route.sites {ι : Type*} : Route ι → Finset ι := by
  classical
  exact fun r => match r with
  | .source i => {i}
  | .pass _ s => s.sites
  | .mix _ s t => s.sites ∪ t.sites

theorem route_mass_nonneg {ι : Type*} (r : Route ι) (hr : r.Valid) (i : ι) :
    0 ≤ r.mass i := by
  classical
  revert hr
  induction r with
  | source j =>
    intro _
    simp only [Route.mass]
    split_ifs <;> norm_num
  | pass len s ih => intro hr; exact ih hr.2
  | mix g s t ihs iht =>
    intro hr
    exact add_nonneg (mul_nonneg (le_of_lt hr.1) (ihs hr.2.2.1))
      (mul_nonneg (by linarith [hr.2.1]) (iht hr.2.2.2))

theorem route_mass_pos_iff {ι : Type*} (r : Route ι) (hr : r.Valid) (i : ι) :
    0 < r.mass i ↔ i ∈ r.sites := by
  classical
  revert hr
  induction r with
  | source j =>
    intro _
    by_cases h : i = j <;> simp [Route.mass, Route.sites, h]
  | pass len s ih => intro hr; exact ih hr.2
  | mix g s t ihs iht =>
    intro hr
    have hs := route_mass_nonneg s hr.2.2.1 i
    have ht := route_mass_nonneg t hr.2.2.2 i
    have hg₀ := hr.1
    have hg₁ : 0 < 1 - g := by linarith [hr.2.1]
    simp only [Route.mass, Route.sites, Finset.mem_union]
    rw [← ihs hr.2.2.1, ← iht hr.2.2.2]
    constructor
    · intro h
      by_cases hsp : 0 < s.mass i
      · exact Or.inl hsp
      · right
        have hz : s.mass i = 0 := le_antisymm (le_of_not_gt hsp) hs
        rw [hz, mul_zero, zero_add] at h
        exact (mul_pos_iff_of_pos_left hg₁).mp h
    · rintro (h | h)
      · exact add_pos_of_pos_of_nonneg (mul_pos hg₀ h) (mul_nonneg (le_of_lt hg₁) ht)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hg₀) hs) (mul_pos hg₁ h)

theorem route_mass_zero_outside {ι : Type*} (r : Route ι) (hr : r.Valid) (i : ι)
    (hi : i ∉ r.sites) : r.mass i = 0 := by
  have hn : ¬ 0 < r.mass i := fun h => hi ((route_mass_pos_iff r hr i).mp h)
  exact le_antisymm (le_of_not_gt hn) (route_mass_nonneg r hr i)

theorem route_mass_total {ι : Type*} [Fintype ι] (r : Route ι) :
    (∑ i, r.mass i) = 1 := by
  classical
  induction r with
  | source j => simp [Route.mass]
  | pass len s ih => exact ih
  | mix g s t ihs iht =>
    simp only [Route.mass, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ihs, iht]
    ring

theorem route_mean_nonneg {ι : Type*} (r : Route ι) (hr : r.Valid) :
    0 ≤ r.meanLength := by
  revert hr
  induction r with
  | source _ => intro _; exact le_rfl
  | pass len s ih => intro hr; exact add_nonneg (le_of_lt hr.1) (ih hr.2)
  | mix g s t ihs iht =>
    intro hr
    exact add_nonneg (mul_nonneg (le_of_lt hr.1) (ihs hr.2.2.1))
      (mul_nonneg (by linarith [hr.2.1]) (iht hr.2.2.2))

theorem route_distance_formula {ι : Type*} [Fintype ι]
    (r : Route ι) (z : ι → ℝ) (x : ℝ) :
    r.distance z x = r.meanLength + ∑ i, r.mass i * |z i - x| := by
  classical
  induction r with
  | source j => simp [Route.distance, Route.meanLength, Route.mass, ite_mul]
  | pass len s ih => simp only [Route.distance, Route.meanLength, Route.mass, ih]; ring
  | mix g s t ihs iht =>
    simp only [Route.distance, Route.meanLength, Route.mass, ihs, iht,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring

theorem route_sum_sites {ι : Type*} [Fintype ι] (r : Route ι) (hr : r.Valid)
    (f : ι → ℝ) :
    (∑ i : r.sites, r.mass i.val * f i.val) = ∑ i, r.mass i * f i := by
  classical
  rw [Finset.sum_coe_sort]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [route_mass_zero_outside r hr i hi, zero_mul]

theorem route_sites_total {ι : Type*} [Fintype ι] (r : Route ι) (hr : r.Valid) :
    (∑ i : r.sites, r.mass i.val) = 1 := by
  have hs := route_sum_sites r hr (fun _ => 1)
  simpa [route_mass_total] using hs

theorem route_sites_nonempty {ι : Type*} [Fintype ι] (r : Route ι) (hr : r.Valid) :
    r.sites.Nonempty := by
  classical
  by_contra h
  have hz : r.sites = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hs := route_sites_total r hr
  simp [hz] at hs

/-- A raw ranked network node. Its parent vertices precede it, so expansion
terminates. Mix edges are the two parental alternatives of a binary reticulation. -/
inductive RankedStep {N : ℕ} (v : Fin N) where
  | source
  | pass (p : Fin N) (before : p.val < v.val) (len : ℝ)
  | mix (p q : Fin N) (beforeP : p.val < v.val) (beforeQ : q.val < v.val)
      (lenP lenQ gamma : ℝ)

def RankedStep.Valid {N : ℕ} {v : Fin N} : RankedStep v → Prop
  | .source => True
  | .pass _ _ len => 0 < len
  | .mix p q _ _ lenP lenQ gamma =>
      p ≠ q ∧ 0 < lenP ∧ 0 < lenQ ∧ 0 < gamma ∧ gamma < 1

def dagSource {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (v : Fin N) : Prop :=
  match P v with
  | .source => True
  | _ => False

def dagArc {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (u v : Fin N) : Prop :=
  match P v with
  | .source => False
  | .pass p _ _ => u = p
  | .mix p q _ _ _ _ _ => u = p ∨ u = q

def dagRoute {N : ℕ} (P : ∀ v : Fin N, RankedStep v) (v : Fin N) : Route (Fin N) :=
  match P v with
  | .source => .source v
  | .pass p _ len => .pass len (dagRoute P p)
  | .mix p q _ _ lenP lenQ gamma =>
      .mix gamma (.pass lenP (dagRoute P p)) (.pass lenQ (dagRoute P q))
termination_by v.val
decreasing_by assumption

theorem dag_route_valid {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (hP : ∀ v, (P v).Valid) (v : Fin N) : (dagRoute P v).Valid := by
  generalize hv : v.val = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    cases hs : P v with
    | source => rw [dagRoute, hs]; trivial
    | pass p hp len =>
      have hlen : 0 < len := by simpa [hs, RankedStep.Valid] using hP v
      rw [dagRoute, hs]
      exact ⟨hlen, ih p.val (by omega) p rfl⟩
    | mix p q hp hq lenP lenQ gamma =>
      have hh : p ≠ q ∧ 0 < lenP ∧ 0 < lenQ ∧ 0 < gamma ∧ gamma < 1 := by
        simpa [hs, RankedStep.Valid] using hP v
      rw [dagRoute, hs]
      exact ⟨hh.2.2.2.1, hh.2.2.2.2,
        ⟨hh.2.1, ih p.val (by omega) p rfl⟩,
        ⟨hh.2.2.1, ih q.val (by omega) q rfl⟩⟩

theorem dag_route_sites_source {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (v s : Fin N) (hs : s ∈ (dagRoute P v).sites) : dagSource P s := by
  have hAll : ∀ m, ∀ v : Fin N, v.val = m →
      ∀ s, s ∈ (dagRoute P v).sites → dagSource P s := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro v hv s hs
      cases hstep : P v with
      | source =>
        rw [dagRoute, hstep] at hs
        have heq : s = v := by simpa [Route.sites] using hs
        subst s
        simp [dagSource, hstep]
      | pass p hp len =>
        rw [dagRoute, hstep] at hs
        exact ih p.val (by omega) p rfl s hs
      | mix p q hp hq lenP lenQ gamma =>
        rw [dagRoute, hstep] at hs
        have hor : s ∈ (dagRoute P p).sites ∨ s ∈ (dagRoute P q).sites := by
          simpa [Route.sites] using hs
        rcases hor with hs | hs
        · exact ih p.val (by omega) p rfl s hs
        · exact ih q.val (by omega) q rfl s hs
  exact hAll v.val v rfl s hs

theorem dag_route_mean_pos {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (hP : ∀ v, (P v).Valid) (v : Fin N) (hv : ¬ dagSource P v) :
    0 < (dagRoute P v).meanLength := by
  cases hs : P v with
  | source => exact (hv (by simp [dagSource, hs])).elim
  | pass p hp len =>
    have hlen : 0 < len := by simpa [hs, RankedStep.Valid] using hP v
    have hn := route_mean_nonneg (dagRoute P p) (dag_route_valid P hP p)
    rw [dagRoute, hs]
    exact add_pos_of_pos_of_nonneg hlen hn
  | mix p q hp hq lenP lenQ gamma =>
    have hh : p ≠ q ∧ 0 < lenP ∧ 0 < lenQ ∧ 0 < gamma ∧ gamma < 1 := by
      simpa [hs, RankedStep.Valid] using hP v
    have hnP := route_mean_nonneg (dagRoute P p) (dag_route_valid P hP p)
    have hnQ := route_mean_nonneg (dagRoute P q) (dag_route_valid P hP q)
    rw [dagRoute, hs]
    change 0 < gamma * (lenP + (dagRoute P p).meanLength) +
      (1 - gamma) * (lenQ + (dagRoute P q).meanLength)
    apply add_pos
    · exact mul_pos hh.2.2.2.1 (add_pos_of_pos_of_nonneg hh.2.1 hnP)
    · exact mul_pos (by linarith [hh.2.2.2.2])
        (add_pos_of_pos_of_nonneg hh.2.2.1 hnQ)

theorem dag_route_source_bound {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v) (v : Fin N) :
    (dagRoute P v).sites.card ≤ roleCount role .source := by
  classical
  have hsub : (dagRoute P v).sites ⊆ Finset.univ.filter (fun s => dagSource P s) := by
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dag_route_sites_source P v s hs⟩
  have hc : (Finset.univ.filter (fun s => dagSource P s)).card =
      roleCount role .source := by
    unfold roleCount
    simp_rw [hsource]
    simp
  rw [← hc]
  exact Finset.card_le_card hsub

theorem graph_reticulation_lower_for_route {N : ℕ}
    (P : ∀ v : Fin N, RankedStep v) (role : Fin N → VertexRole)
    (hsource : ∀ v, role v = .source ↔ dagSource P v)
    (hdegree : BinaryDegrees (dagArc P) role) (hsink : roleCount role .sink = 1)
    (v : Fin N) :
    (dagRoute P v).sites.card - 1 ≤ roleCount role .hybrid := by
  have hs := dag_route_source_bound P role hsource v
  have hr := one_sink_reticulation_lower (dagArc P) role hdegree hsink
  omega

/-- Convert the actual positive routing law of a ranked graph to the
strict-interior physical law used by the fibre decoder. -/
noncomputable def routeAtom {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (v : Fin N) (t : ℕ → ℝ) (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (s : (dagRoute P v).sites) : Atom :=
  physicalAtom t (edge s.val) ((dagRoute P v).mass s.val) (z s.val)

theorem dag_attachment_law {N : ℕ} (P : ∀ v : Fin N, RankedStep v)
    (hP : ∀ v, (P v).Valid) (v : Fin N)
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ)
    (edge : Fin N → ℕ) (z : Fin N → ℝ)
    (hedge : ∀ s, dagSource P s → edge s < n)
    (hleft : ∀ s, dagSource P s → t (edge s) < z s)
    (hright : ∀ s, dagSource P s → z s < t (edge s + 1)) :
    Valid n (routeAtom P v t edge z) ∧
      weight (routeAtom P v t edge z) = 1 ∧
      ∀ j, profile t (dagRoute P v).meanLength (routeAtom P v t edge z) j =
        (dagRoute P v).distance z (t j) := by
  have hv := dag_route_valid P hP v
  have hw (s : (dagRoute P v).sites) : 0 < (dagRoute P v).mass s.val :=
    (route_mass_pos_iff (dagRoute P v) hv s.val).mpr s.property
  have hsrc (s : (dagRoute P v).sites) : dagSource P s.val :=
    dag_route_sites_source P v s.val s.property
  have hl (s : (dagRoute P v).sites) : t (edge s.val) < z s.val := hleft s.val (hsrc s)
  have hr (s : (dagRoute P v).sites) : z s.val < t (edge s.val + 1) := hright s.val (hsrc s)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact ⟨(physicalAtom_spec t (edge s.val) _ (z s.val) (hw s) (hl s) (hr s)).1,
      hedge s.val (hsrc s)⟩
  · unfold routeAtom
    rw [physical_law_weight t (fun s => edge s.val) (fun s => (dagRoute P v).mass s.val)
      (fun s => z s.val) hw hl hr]
    exact route_sites_total (dagRoute P v) hv
  · intro j
    unfold routeAtom
    rw [physical_law_profile t ht (fun s => edge s.val)
      (fun s => (dagRoute P v).mass s.val) (fun s => z s.val) hw hl hr]
    rw [route_sum_sites (dagRoute P v) hv (fun s => |z s - t j|)]
    exact (route_distance_formula (dagRoute P v) z (t j)).symm

end PathAttachment

end
