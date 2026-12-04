import RepresentativeLadder.Defs

namespace RepresentativeLadderChallenge
open RepresentativeLadder

/-- Two different early slots and one late slot display all resolutions. -/
theorem two_early_one_late {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (he : ∀ t, 0 < late t)
    (i j k : Fin s) (different : i ≠ j) (a b c : ℕ)
    (ha : a < early i) (hb : b < early j) (hx : c < late k) :
    AllThree early late (earlyLeaf i a) (earlyLeaf j b) (lateLeaf k c) := by
  sorry

/-- A single early slot and two different late slots display all resolutions. -/
theorem one_early_two_late {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (he : ∀ t, 0 < late t)
    (i j k : Fin s) (ordered : j < k) (a b c : ℕ)
    (ha : a < early i) (hb : b < late j) (hx : c < late k) :
    AllThree early late (earlyLeaf i a) (lateLeaf j b) (lateLeaf k c) := by
  sorry

/-- Three distinct late stages admit both adjacent-pair resolutions. -/
theorem late_adjacent_pairs {s : ℕ} (early late : Fin s → ℕ)
    (hc : ∀ t, 0 < early t) (he : ∀ t, 0 < late t)
    (i j k : Fin s) (hij : i < j) (hjk : j < k) (a b c : ℕ)
    (ha : a < late i) (hb : b < late j) (hx : c < late k) :
    Displays s early late (lateLeaf i a) (lateLeaf j b) (lateLeaf k c) ∧
    Displays s early late (lateLeaf j b) (lateLeaf k c) (lateLeaf i a) := by
  sorry

/-- Existence part of weighted uniform relabelling, with cleared denominators. -/
theorem relabelling_lower_bound {n : ℕ} (size : 3 ≤ n)
    (cert : Fin n → Fin n → Fin n → Bool) (rows : List (WeightedTriple n)) :
    ∃ label : Equiv.Perm (Fin n),
      n * (n - 1) * (n - 2) * coveredWeight cert rows label ≥
        orderedCount cert * totalWeight rows := by
  sorry

end RepresentativeLadderChallenge
