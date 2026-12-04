import AlignmentConfidence.Main

open scoped BigOperators

namespace AlignmentConfidence

theorem grouped_partner_agreement {n m : ℕ} (column : Fin n → Fin m)
    (w agree : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ c : Fin m, ColumnGroupWeight column w c * columnMean column w agree c) =
      ∑ i : Fin n, w i * agree i := by
  -- Group claims by their own candidate column, including groups of zero weight.
  sorry

theorem three_pair_interval (pAB pAC pBC t : ℝ) :
    (∃ n a b c : ℝ, 0 ≤ n ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ t ∧
      n + a + b + c + t = 1 ∧ a + t = pAB ∧ b + t = pAC ∧ c + t = pBC) ↔
      max 0 ((pAB + pAC + pBC - 1) / 2) ≤ t ∧ t ≤ min pAB (min pAC pBC) := by
  -- Eliminate the five atom masses and use the lower and upper inequalities.
  sorry

theorem alignment_flow_representation {v e : ℕ} (G : AlignmentDAG v e) (f : Fin e → ℝ) :
    UnitFlow G f ↔ ∃ P : PathLaw G, ∀ a, arcMarginal P a = f a := by
  -- Decompose the finite, nonnegative, acyclic unit flow into source-to-sink paths.
  sorry

theorem additive_arc_score {v e : ℕ} {G : AlignmentDAG v e}
    (P : PathLaw G) (score : Fin e → ℝ) :
    (∑ p ∈ P.support, P.mass p * (p.map score).sum) =
      ∑ a : Fin e, arcMarginal P a * score a := by
  -- Use acyclicity for edge uniqueness, then interchange the two finite sums.
  sorry

theorem anchored_segment_interval {v e : ℕ} (G : AlignmentDAG v e) (f : Fin e → ℝ)
    (hf : UnitFlow G f) (first : Fin e) (rest : List (Fin e))
    (i j : Fin v) (hs : follows G i (first :: rest) j)
    (cap : ℝ) (hcap : ∀ a ∈ first :: rest, cap ≤ f a)
    (hattain : ∃ a ∈ first :: rest, f a = cap) :
    let low := max 0 (f first - (rest.map (fun a => outMass G f (G.tail a) - f a)).sum)
    {x : ℝ | ∃ P : PathLaw G, (∀ a, arcMarginal P a = f a) ∧
       segmentMass P (first :: rest) = x} = Set.Icc low cap := by
  -- Use reservoir routing for the floor, path subtraction for the ceiling and convexity.
  sorry

end AlignmentConfidence
