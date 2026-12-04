module

public import ExplicitCover.Defs

set_option autoImplicit false

@[expose] public section

namespace ExplicitCoverChallenge

open ExplicitCover

theorem canonical_profile (T : Tree) (ht : T.labels.Nodup) (o : Orientation) :
    Minimal T (T.canonical o) ∧
    ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T (T.canonical o) A survival ↔ Extends o (T.profile A survival) := by
  sorry

theorem minimal_profile (T : Tree) (ht : T.labels.Nodup) (S : List Pick)
    (hs : Minimal T S) :
    ∃ o : Orientation, ∀ A : Finset ℕ, Target T A → ∀ survival : Bool,
      Covers T S A survival ↔ Extends o (T.profile A survival) := by
  sorry

theorem coverable_iff_colorable (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (k : ℕ) :
    Coverable T F k ↔ Coloring F (Conflict T) k := by
  sorry

theorem two_coloring_sparsification (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A)
    (choose : Position → Bool → Finset ℕ)
    (hchoose : ∀ p s, (Bucket T F p s).Nonempty → choose p s ∈ Bucket T F p s) :
    Coloring F (SparseConflict T choose) 2 ↔ Coloring F (Conflict T) 2 := by
  sorry

theorem comb_target_size (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (v : ℕ) (hv : v ∈ V) :
    Target (combTree E) (combTarget E v) ∧ 0 ∈ combTarget E v ∧
    (combTarget E v).card = 1 + (E.filter fun e => e.1 == v || e.2 == v).length := by
  sorry

theorem comb_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (k : ℕ) :
    (∀ u ∈ V, ∀ v ∈ V, Conflict (combTree E) (combTarget E u) (combTarget E v) ↔
      GraphAdj E u v) ∧
    (Coverable (combTree E) (V.image (combTarget E)) k ↔ Coloring V (GraphAdj E) k) := by
  sorry

theorem perfect_graph_reduction (V : Finset ℕ) (E : List (ℕ × ℕ)) (hg : ValidGraph V E)
    (h k : ℕ) (hp : E.length ≤ 2^h) :
    (∀ u ∈ V, ∀ v ∈ V,
      Conflict (perfectFrom h 0) (perfectTarget h E u) (perfectTarget h E v) ↔
        GraphAdj E u v) ∧
    (Coverable (perfectFrom h 0) (V.image (perfectTarget h E)) k ↔
      Coloring V (GraphAdj E) k) := by
  sorry

end ExplicitCoverChallenge
