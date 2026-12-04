import Mathlib

namespace BlobLevels

def starSurvives (p beta : ℝ) : Prop := p ≤ beta

def t1Rejects (p alpha : ℝ) : Prop := p < alpha

noncomputable def suffixCost (rows cols i j : ℕ) (cost : ℕ → ℕ → WithTop ℝ) : WithTop ℝ :=
  (Finset.Ico i rows).inf fun a =>
    (Finset.Ico j cols).inf fun b => cost a b

def weightedMinimaxBound (falseCost missCost gap : ℝ) : ℝ :=
  (falseCost * missCost) / (falseCost + missCost) * (1 - gap)

end BlobLevels
