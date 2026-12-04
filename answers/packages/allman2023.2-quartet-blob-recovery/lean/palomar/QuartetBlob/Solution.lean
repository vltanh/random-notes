import QuartetBlob.Model

open scoped BigOperators

namespace QuartetBlobDraft
open QuartetBlob

variable {n : ℕ}

theorem anchor_same_arc_comparison (a b x y : Gap n)
    (hd : ({a,b,x,y} : Finset (Gap n)).card = 4)
    (hs : openArc a b x ↔ openArc a b y) :
    crossing a y b x ↔
      ((openArc a b x ∧ beforeFrom a x y) ∨
       (¬ openArc a b x ∧ beforeFrom a y x)) := by
  sorry

theorem circular_split_boundary (s : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) (e : Key n) (hne : nontrivial e) :
    boundaryOracle (displayed s) e ↔ e ∈ s := by
  sorry

theorem read_split_fingerprint (s : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) :
    fingerprintRead (displayed s) = s := by
  sorry

theorem theta_switch_union (b : Theta n) :
    displayedThetaSplits b = thetaFingerprint b := by
  sorry

theorem different_center_overlap (g h a b c d : Gap n) (hne : g ≠ h) :
    star g a b ∩ star h c d ⊆ {key g h} := by
  sorry

theorem same_endpoint_overlap (u v : Gap n) (hlt : u < v) (g : Gap n)
    (hg : g = u ∨ g = v) :
    star g u v ∩ star g v u ⊆ {key u v} := by
  sorry

theorem fingerprint_cardinality_check (chosen target : Finset (Key n)) :
    chosen.card = target.card ∧ (chosen ∩ target).card = target.card ↔ chosen = target := by
  sorry

theorem exact_quartet_fingerprint_equivalence (s t : Finset (Key n))
    (hs : ∀ e ∈ s, nontrivial e) (ht : ∀ e ∈ t, nontrivial e) :
    (∀ a b c d, displayed s a b c d ↔ displayed t a b c d) ↔ s = t := by
  sorry

end QuartetBlobDraft
