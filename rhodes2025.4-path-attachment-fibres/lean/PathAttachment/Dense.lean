import PathAttachment.Feasibility

noncomputable section

namespace PathAttachment

/-- An explicit profile of canonical masses with one positive run. -/
def uniformMass (L : ℕ) (j : ℕ) : ℝ :=
  if j < L then 1 / (L : ℝ) else 0

def uniformRun (L : ℕ) (hL : 0 < L) :
    RunSystem 1 (L - 1) (uniformMass L) where
  start := fun _ => 0
  length := fun _ => L
  length_pos := fun _ => hL
  bound := by intro i; omega
  separated := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  nonneg := by
    intro j
    unfold uniformMass
    split_ifs <;> positivity
  support := by
    intro j
    constructor
    · intro hp
      have hj : j < L := by
        by_contra h
        simp [uniformMass, h] at hp
      exact ⟨0, Nat.zero_le j, by simpa using hj⟩
    · rintro ⟨i, hi0, hi1⟩
      change 0 < uniformMass L j
      have hj : j < L := by simpa using hi1
      rw [uniformMass, if_pos hj]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr hL)

theorem uniform_run_cost (L : ℕ) (hL : 0 < L) :
    (uniformRun L hL).cost = (L + 1) / 2 := by
  simp [RunSystem.cost, uniformRun]

theorem uniform_mass_total (L : ℕ) (hL : 0 < L) :
    (∑ j ∈ Finset.range L, uniformMass L j) = 1 := by
  have hn : (L : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hL)
  calc
    (∑ j ∈ Finset.range L, uniformMass L j) =
        ∑ _j ∈ Finset.range L, (1 / (L : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [uniformMass, if_pos (Finset.mem_range.mp hj)]
    _ = (L : ℝ) * (1 / (L : ℝ)) := by simp
    _ = 1 := by field_simp [hn]

/-- The optimal strict-interior source law for uniform knot masses is
normalized and has exactly ceil(L/2) sources, at every size L >= 2. -/
theorem uniform_minimum_sites (L : ℕ) (hL : 2 ≤ L) :
    let R := uniformRun L (by omega)
    Valid (L - 1) (coverAtom (uniformMass L) R.edges) ∧
    weight (coverAtom (uniformMass L) R.edges) = 1 ∧
    (∀ j, mass (coverAtom (uniformMass L) R.edges) j = uniformMass L j) ∧
    Fintype.card R.edges = (L + 1) / 2 ∧
    ∀ (ι : Type*) [Fintype ι] (A : ι → Atom),
      (∀ i, (A i).Positive) → (∀ j, mass A j = uniformMass L j) →
        (L + 1) / 2 ≤ Fintype.card ι := by
  let R := uniformRun L (by omega)
  have hr : ∀ i, 2 ≤ R.length i := by intro i; exact hL
  obtain ⟨hv, hm, hc, hlo⟩ := run_minimum_sites R hr
  have hw : weight (coverAtom (uniformMass L) R.edges) = 1 := by
    rw [← mass_total (L - 1) _ (fun i => (hv i).2)]
    simp_rw [hm]
    rw [show L - 1 + 1 = L by omega]
    exact uniform_mass_total L (by omega)
  have hcost : R.cost = (L + 1) / 2 := uniform_run_cost L _
  refine ⟨hv, hw, hm, hc.trans hcost, ?_⟩
  intro ι _ A ha hmass
  rw [← hcost]
  exact hlo ι A ha hmass

/-- Uniform masses on 2r+2 knots force r+1 attachment sites. Combined
with the binary degree identity and the ladder, they force r reticulations
within the stated fixed-backbone class. -/
theorem arbitrarily_large_site_minimum (r : ℕ) :
    (uniformRun (2 * r + 2) (by omega)).cost = r + 1 := by
  rw [uniform_run_cost]
  omega

end PathAttachment
