import QuintetIdeals.Defs

open QuintetIdeals

namespace QuintetIdealsChallenge

/-- The reduced affine kernel for the root on the pendant edge to B. -/
theorem pendant_root_reduced_kernel :
    isFullReducedIdeal model0 numerator0 := by
  sorry

/-- The reduced affine kernel for the root on the cycle edge into the hybrid. -/
theorem hybrid_arc_root_reduced_kernel :
    isFullReducedIdeal model4 numerator4 := by
  sorry

/-- The reduced affine kernel for the root on the B–C cycle edge. -/
theorem next_arc_root_reduced_kernel :
    isFullReducedIdeal model5 numerator5 := by
  sorry

/-- Transport of the full affine ideal under the source-coordinate reflection. -/
theorem kernel_under_reflection {R S : Type*} [CommRing R] [CommRing S]
    (map : R →+* S) (reflect : R ≃+* R) :
    (map.comp reflect.toRingHom).ker = Ideal.comap reflect.toRingHom map.ker := by
  sorry

end QuintetIdealsChallenge
