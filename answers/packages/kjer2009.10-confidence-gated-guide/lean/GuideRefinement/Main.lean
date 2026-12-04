import Mathlib

open scoped BigOperators

noncomputable section

namespace GuideRefinement

/-- Every accepted block has a finite, nonempty menu of retained-column masks. -/
structure Model (Block Guide : Type) where
  Mask : Block → Type
  finiteMask : ∀ b, Fintype (Mask b)
  nonemptyMask : ∀ b, Nonempty (Mask b)
  core : Guide → ℤ
  cost : (b : Block) → Guide → Mask b → ℤ

def improvement {B G : Type} (M : Model B G) (u v : G)
    (scenario : (b : B) → M.Mask b) [Fintype B] : ℤ :=
  (M.core u - M.core v) + ∑ b, (M.cost b u (scenario b) - M.cost b v (scenario b))

def blockMargin {B G : Type} (M : Model B G) (u v : G) (b : B) : ℤ := by
  letI := M.finiteMask b
  letI := M.nonemptyMask b
  let costs := Finset.univ.image (fun w : M.Mask b => M.cost b u w - M.cost b v w)
  exact costs.min' (by
    let w := Classical.choice (M.nonemptyMask b)
    exact ⟨_, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩⟩)

def margin {B G : Type} (M : Model B G) [Fintype B] (u v : G) : ℤ :=
  (M.core u - M.core v) + ∑ b, blockMargin M u v b

/-- A block is admitted only when every one of its base columns passes. -/
def passes {C : Type} (confidence : C → ℚ) (threshold : ℚ) : Prop :=
  ∀ c, threshold ≤ confidence c

end GuideRefinement
