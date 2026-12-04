import OrchardMu.Defs

open OrchardMu

namespace OrchardMuChallenge

theorem valid_network_pair :
    semiBinaryStackFree left ∧ semiBinaryStackFree right := by
  sorry

theorem complete_orchard_certificates :
    Complete left leftCertificate ∧ Complete right rightCertificate := by
  sorry

theorem vertexwise_path_counts (v : Fin 25) (i : Fin 7) :
    mu left v.val i = mu right v.val i := by
  sorry

theorem distinguish_fixed_leaf_parents :
    ¬ labelIsomorphism left right := by
  sorry

end OrchardMuChallenge
