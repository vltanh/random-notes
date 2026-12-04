import FiveCycleImages.Defs

open FiveCycleImages

namespace FiveCycleImagesChallenge

theorem pendant_B_image (o : Obs9) :
    member04 false o ↔ ∃! p : Params, domain04 p ∧ output04 false p = o := by
  sorry

theorem hybrid_arc_image (o : Obs9) :
    member04 true o ↔ ∃! p : Params, domain04 p ∧ output04 true p = o := by
  sorry

theorem next_arc_image (o : Obs9) :
    member5 o ↔ ∃! p : Params, domain5 p ∧ output5 p = o := by
  sorry

theorem pendant_C_image (o : Obs8) :
    member1 o ↔ ∃! p : Params, domain1 p ∧ output1 p = o := by
  sorry

theorem central_arc_image (o : Obs8) :
    member6 o ↔ ∃! p : Params, domain6 p ∧ output6 p = o := by
  sorry

end FiveCycleImagesChallenge
