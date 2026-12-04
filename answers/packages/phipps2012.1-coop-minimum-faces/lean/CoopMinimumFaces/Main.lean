import CoopMinimumFaces.Defs

namespace CoopMinimumFaces

theorem normalized_size_bounds (g : PlaneMap) (h : normalized g) :
    hiddenCount g + 2 ≤ g.terminals.length + 2 * rank g ∧
    g.edges.length + 3 ≤ 2 * g.terminals.length + 3 * rank g := by
  sorry

theorem small_realization (g : PlaneMap) (d : MetricTable)
    (h : isCOOP g) (dist : realizes g d) :
    ∃ small, normalized small ∧ realizes small d ∧
      small.terminals.length = g.terminals.length ∧ rank small ≤ rank g ∧
      small.vertices.card ≤ g.terminals.length + 2 * Nat.choose (Nat.choose g.terminals.length 2) 2 := by
  sorry

theorem certificate_exact (g : PlaneMap) (d : MetricTable) (c : connected g) (w : nonnegative g)
    (terms : ∀ t ∈ g.terminals, t ∈ g.vertices) :
    realizes g d ↔ ∃ p, satisfiesPotential g d p := by
  sorry

theorem cheapest_sides_are_nested (g : PlaneMap) (w : nonnegative g)
    (allGaps : g.terminals.toFinset ⊆ g.vertices)
    {a b : Finset ℕ} (ab : a ⊆ b) (bgaps : b ⊆ g.terminals.toFinset) :
    (∃ u, minimalCheapest g a u) ∧ (∃ v, minimalCheapest g b v) ∧
    ∀ u v, minimalCheapest g a u → minimalCheapest g b v → u ⊆ v := by
  sorry

theorem bounded_faces_iff_bounded_hidden (n cap : ℕ) (d : MetricTable)
    (nt : 3 ≤ n) (dist : wellFormedTable n d) :
    (∃ g, isCOOP g ∧ g.terminals.length = n ∧ realizes g d ∧ rank g ≤ cap) ↔
    ∃ dual, diskEmbedded dual ∧ dual.terminals.length = n ∧
      cutRealizes dual d ∧ hiddenCount dual ≤ cap := by
  sorry

theorem faces_lower_from_edges (n lower : ℕ) (d : MetricTable)
    (bound : ∀ g, diskEmbedded g → g.terminals.length = n → realizes g d →
      lower ≤ g.edges.length)
    (g : PlaneMap) (coop : isCOOP g) (nTaxa : g.terminals.length = n) (values : realizes g d) :
    lower + 3 ≤ 2 * n + 3 * rank g := by
  sorry

end CoopMinimumFaces
