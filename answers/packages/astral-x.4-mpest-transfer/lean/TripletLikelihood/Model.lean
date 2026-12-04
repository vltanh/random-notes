import Mathlib

namespace TripletLikelihoodDraft

open Finset
open scoped BigOperators

structure Row (Edge : Type*) where
  path : Finset Edge
  concordant : ℕ
  discordant : ℕ

/-- The fixed-topology log pseudolikelihood of one ancestor-pair class. -/
noncomputable def binScore (concordant discordant : ℕ) (t : ℝ) : ℝ :=
  (concordant : ℝ) * Real.log (1 - (2 / 3 : ℝ) * Real.exp (-t)) -
    (discordant : ℝ) * (Real.log 3 + t)

noncomputable def pathLength {Edge : Type*}
    (lengths : Edge → ℝ) (row : Row Edge) : ℝ :=
  ∑ edge ∈ row.path, lengths edge

noncomputable def score {Edge : Type*}
    (rows : List (Row Edge)) (lengths : Edge → ℝ) : ℝ :=
  (rows.map (fun row => binScore row.concordant row.discordant (pathLength lengths row))).sum

def discordantThrough {Edge : Type*} [DecidableEq Edge]
    (rows : List (Row Edge)) (e : Edge) : ℕ :=
  ((rows.filter (fun r => decide (e ∈ r.path))).map Row.discordant).sum

end TripletLikelihoodDraft
