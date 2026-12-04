import Mathlib

namespace AdaptiveQuintetsDraft

open Finset
open scoped BigOperators

/-- An outgroup is a representative index in the three centroid branches. -/
structure CentroidQuery (Root : Type*) where
  branch : Root → Fin 3
  outgroup : Root → Fin 3

/-- One cardinality-halving law for nonempty candidate edge sets. -/
def Contracts (remaining : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ i < q, 2 * (remaining (i + 1) - 1) ≤ remaining i - 1

/-- Rate of the lineage-count chain with one state per survivor count. -/
def mergeRate (r : ℕ) : ℕ := r.choose 2

/-- Branch transition in the survival coordinate x = exp(-t). -/
noncomputable def survivors (r j : ℕ) (x : ℝ) : ℝ :=
  (∏ v ∈ (Finset.Icc (j + 1) r), (mergeRate v : ℝ)) *
    ∑ w ∈ (Finset.Icc j r),
      x ^ mergeRate w /
        ∏ v ∈ (Finset.Icc j r).erase w,
          ((mergeRate v : ℝ) - (mergeRate w : ℝ))

/-- Uniform bound equivalent to a sup-norm ball on the 15 patterns. -/
def Within (x y : Fin 15 → ℝ) (radius : ℝ) : Prop :=
  ∀ i, |x i - y i| ≤ radius

/-- The exact answers along the deterministic true trajectory. -/
def Follow (first : ℕ) (next : ℕ → ℕ → ℕ) (reply : ℕ → ℕ) : ℕ → ℕ
  | 0 => first
  | k + 1 => let query := Follow first next reply k
             next query (reply query)

end AdaptiveQuintetsDraft
