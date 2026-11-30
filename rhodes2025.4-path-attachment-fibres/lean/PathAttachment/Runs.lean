import PathAttachment.Covers

noncomputable section

namespace PathAttachment

/-- The maximal positive runs of a finite nonnegative mass vector.
Every finite vector has this elementary interval decomposition; the structure
records the endpoints, not any realizability or optimality conclusion. -/
structure RunSystem (b n : ℕ) (p : ℕ → ℝ) where
  start : Fin b → ℕ
  length : Fin b → ℕ
  length_pos : ∀ i, 0 < length i
  bound : ∀ i, start i + length i ≤ n + 1
  separated : ∀ i j, i ≠ j →
    start i + length i < start j ∨ start j + length j < start i
  nonneg : ∀ j, 0 ≤ p j
  support : ∀ j, 0 < p j ↔ ∃ i, start i ≤ j ∧ j < start i + length i

def RunSystem.cost {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : ℕ :=
  ∑ i, (R.length i + 1) / 2

def RunSystem.Slot {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) :=
  Σ i : Fin b, Fin ((R.length i + 1) / 2)

def RunSystem.mark {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (z : R.Slot) : ℕ := R.start z.1 + 2 * z.2.val

def RunSystem.edge {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (z : R.Slot) : ℕ := R.start z.1 + min (2 * z.2.val) (R.length z.1 - 2)

def RunSystem.marks {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : Finset ℕ :=
  Finset.univ.image R.mark

def RunSystem.edges {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) : Finset ℕ :=
  Finset.univ.image R.edge

theorem run_mark_bounds {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (z : R.Slot) : R.start z.1 ≤ R.mark z ∧
      R.mark z < R.start z.1 + R.length z.1 := by
  have hz := z.2.isLt
  unfold RunSystem.mark
  omega

theorem run_edge_bounds {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) (z : R.Slot) :
    R.start z.1 ≤ R.edge z ∧ R.edge z + 1 < R.start z.1 + R.length z.1 := by
  have hl := h z.1
  have hm := Nat.min_le_right (2 * z.2.val) (R.length z.1 - 2)
  unfold RunSystem.edge
  omega

theorem run_mark_injective {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) :
    Function.Injective R.mark := by
  intro a c hac
  have ha := run_mark_bounds R a
  have hc := run_mark_bounds R c
  have hidx : a.1 = c.1 := by
    by_contra hne
    rcases R.separated a.1 c.1 hne with hs | hs <;> omega
  cases a with | mk i x =>
    cases c with | mk j y =>
      dsimp at hidx
      subst j
      congr
      apply Fin.ext
      dsimp [RunSystem.mark] at hac
      omega

theorem run_edge_injective {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) : Function.Injective R.edge := by
  intro a c hac
  have ha := run_edge_bounds R h a
  have hc := run_edge_bounds R h c
  have hidx : a.1 = c.1 := by
    by_contra hne
    rcases R.separated a.1 c.1 hne with hs | hs <;> omega
  cases a with | mk i x =>
    cases c with | mk j y =>
      dsimp at hidx
      subst j
      congr
      apply Fin.ext
      have hx := x.isLt
      have hy := y.isLt
      have hl := h i
      dsimp [RunSystem.edge] at hac
      simp only [Nat.min_def] at hac
      split_ifs at hac <;> omega

theorem run_cardinalities {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) :
    R.edges.card = R.cost ∧ R.marks.card = R.cost := by
  have hc : Fintype.card R.Slot = R.cost := by
    simp [RunSystem.Slot, RunSystem.cost, Fintype.card_sigma]
  constructor
  · unfold RunSystem.edges
    rw [Finset.card_image_of_injective _ (run_edge_injective R h), Finset.card_univ, hc]
  · unfold RunSystem.marks
    rw [Finset.card_image_of_injective _ (run_mark_injective R), Finset.card_univ, hc]

theorem run_marks_separated {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) :
    Separated R.marks := by
  intro i hi j hj hne
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hj
  have ha := run_mark_bounds R a
  have hc := run_mark_bounds R c
  by_cases he : a.1 = c.1
  · unfold RunSystem.mark at *
    rw [he] at *
    omega
  · rcases R.separated a.1 c.1 he with hs | hs
    · left; omega
    · right; omega

theorem run_marks_positive {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p) :
    ∀ j ∈ R.marks, 0 < p j := by
  intro j hj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
  exact (R.support _).mpr ⟨a.1, run_mark_bounds R a⟩

theorem run_covers {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) : Covers p R.edges := by
  refine ⟨R.nonneg, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    have hb := run_edge_bounds R h a
    constructor
    · exact (R.support _).mpr ⟨a.1, hb.1, by omega⟩
    · exact (R.support _).mpr ⟨a.1, by omega, hb.2⟩
  · intro j hj
    obtain ⟨i, hi0, hi1⟩ := (R.support j).mp hj
    let k := (j - R.start i) / 2
    have hk : k < (R.length i + 1) / 2 := by dsimp [k]; omega
    let a : R.Slot := ⟨i, ⟨k, hk⟩⟩
    have he : R.edge a ∈ R.edges := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hl := h i
    have hc : R.edge a = j ∨ R.edge a + 1 = j := by
      dsimp [RunSystem.edge, a, k]
      simp only [Nat.min_def]
      split_ifs <;> omega
    rcases hc with hc | hc
    · exact Or.inl (hc ▸ he)
    · right
      refine ⟨by omega, ?_⟩
      have : j - 1 = R.edge a := by omega
      simpa [this] using he

theorem run_edges_bound {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) : ∀ e ∈ R.edges, e < n := by
  intro e he
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  have hb := run_edge_bounds R h a
  have hr := R.bound a.1
  omega

/-- Closed-form optimum, with an explicit positive law on selected path edges. -/
theorem run_minimum_sites {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (h : ∀ i, 2 ≤ R.length i) :
    Valid n (coverAtom p R.edges) ∧
    (∀ j, mass (coverAtom p R.edges) j = p j) ∧
    Fintype.card R.edges = R.cost ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom),
      (∀ i, (A i).Positive) → (∀ j, mass A j = p j) → R.cost ≤ Fintype.card ι := by
  have hc := run_covers R h
  obtain ⟨he, hm⟩ := run_cardinalities R h
  have cert := certified_minimum p R.edges R.marks hc (run_marks_separated R)
    (run_marks_positive R) (hm.trans he.symm)
  refine ⟨?_, cert.2.1, ?_, ?_⟩
  · intro i
    exact ⟨cert.1 i, run_edges_bound R h i.val i.property⟩
  · simpa using he
  · intro ι _ A ha hmass
    rw [← he]
    exact cert.2.2 ι A ha hmass

theorem singleton_run_obstruction {ι : Type*} [Fintype ι] {b n : ℕ} {p : ℕ → ℝ} (R : RunSystem b n p)
    (i : Fin b) (hi : R.length i = 1) :
    ¬ ∃ (A : ι → Atom),
      (∀ a, (A a).Positive) ∧ ∀ j, mass A j = p j := by
  rintro ⟨A, hpos, hm⟩
  have hp : 0 < mass A (R.start i) := by
    rw [hm]
    exact (R.support _).mpr ⟨i, le_rfl, by omega⟩
  have hneighbour : ∀ j, (j + 1 = R.start i ∨ j = R.start i + 1) → ¬ 0 < p j := by
    intro j hj hjp
    obtain ⟨a, ha0, ha1⟩ := (R.support j).mp hjp
    by_cases heq : a = i
    · subst a; rcases hj with hj | hj <;> omega
    · rcases R.separated a i heq with hs | hs <;>
        rcases hj with hj | hj <;> omega
  rcases no_isolated_mass A hpos (R.start i) hp with hp | hp
  · apply hneighbour (R.start i - 1) (Or.inl (by omega))
    simpa [hm] using hp.2
  · apply hneighbour (R.start i + 1) (Or.inr rfl)
    simpa [hm] using hp

end PathAttachment
