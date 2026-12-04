import WeightedOrchardMu.Defs

open WeightedOrchardMu

namespace WeightedOrchardMuChallenge

theorem terminal_reticulation_weight (g : Graph) (b q : ℕ)
    (hg : valid g) (hb : b ∈ g.taxa) (hq : parents g b = {q})
    (degree : 2 ≤ indegree g q) :
    R g q = 1 ∧ W g q = indegree g q - 1 := by
  sorry

theorem retained_endpoint_weight_loss (d A B : ℕ)
    (hd : 3 ≤ d) (hpaths : A ≤ B) :
    (d - 1) * B - (d - 2) * (B - A) = (d - 2) * A + B := by
  sorry

theorem same_reduction_same_encoding {g h g' : Graph} (p : ℕ × ℕ)
    (hg : valid g) (hh : valid h) (taxa : g.taxa = h.taxa)
    (same : encoding g = encoding h) (move : legalReduction g p g') :
    ∃ h', legalReduction h p h' ∧ encoding g' = encoding h' := by
  sorry

theorem strong_orchard_encoding {g h : Graph}
    (hg : valid g) (hh : valid h) (taxa : g.taxa = h.taxa)
    (orchard : Orchard g) (same : encoding g = encoding h) : LabelIso g h := by
  sorry

end WeightedOrchardMuChallenge
