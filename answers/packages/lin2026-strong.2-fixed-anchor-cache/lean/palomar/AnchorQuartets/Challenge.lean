import AnchorQuartets

open AnchorQuartets
open scoped BigOperators

namespace AnchorQuartetsChallenge

theorem symmetric_fiber_mass {Ω V : Type} [DecidableEq Ω] [DecidableEq V]
    (event : Finset Ω) (pair : Ω → Finset V) (weight : Ω → ℝ)
    (p q : Finset V)
    (e : {ω // ω ∈ fiber event pair p} ≃ {ω // ω ∈ fiber event pair q})
    (hw : ∀ ω : {ω // ω ∈ fiber event pair p}, weight (e ω).val = weight ω.val) :
    (∑ ω ∈ fiber event pair p, weight ω) =
      ∑ ω ∈ fiber event pair q, weight ω := by
  sorry

theorem collision_after_excluding_anchor {V : Type} [DecidableEq V]
    (w : Finset V) (r : V) (collision : Finset (Finset V)) (s : ℕ)
    (hsize : w.card = s + 2) (hr : r ∈ w) (hs : 4 ≤ s)
    (hp : ∀ p ∈ collision, p.card = 2 ∧ p ⊆ w)
    (hd : ∀ x ∈ w, (collision.filter (fun p => x ∈ p)).card ≤ 4) :
    ((allowedPairs w r collision).card : ℝ) / ((s+1).choose 2 : ℝ) ≤ 4 / (s : ℝ) := by
  sorry

theorem one_round_soundness (accept miss collision : ℝ)
    (m s : ℕ) (hm : 0 < m) (hs : 144 * m ≤ s)
    (ha : accept ≤ miss + collision) (hmiss : miss ≤ 1/6)
    (hcollision : collision ≤ 24 * (m : ℝ) / (s : ℝ)) :
    accept ≤ 1/3 := by
  sorry

theorem anchored_cache_count {V : Type} [DecidableEq V]
    (u : Finset V) (r : V) (verification : Finset (Finset V)) (m : ℕ)
    (hr : r ∈ u) (hv : verification.card ≤ m) :
    (anchoredLocations u r ∪ verification).card ≤ (u.card-1).choose 3 + m := by
  sorry

end AnchorQuartetsChallenge
