import Mathlib

open scoped BigOperators

namespace QuartetBlob

abbrev Gap (n : ℕ) := Fin n
abbrev Key (n : ℕ) := Gap n × Gap n

variable {n : ℕ}

def key (a b : Gap n) : Key n :=
  (min a b, max a b)

def nontrivial (e : Key n) : Prop :=
  e.1 < e.2 ∧ 1 < e.2.val - e.1.val ∧ e.2.val - e.1.val < n - 1

def closedArc (a b x : Gap n) : Prop :=
  if a ≤ b then a ≤ x ∧ x ≤ b else a ≤ x ∨ x ≤ b

def halfOpenArc (a b x : Gap n) : Prop :=
  if a ≤ b then a ≤ x ∧ x < b else a ≤ x ∨ x < b

def openArc (a b x : Gap n) : Prop :=
  halfOpenArc a b x ∧ x ≠ a

def beforeFrom (a x y : Gap n) : Prop :=
  (a ≤ x ∧ y < a) ∨ ((a ≤ x ↔ a ≤ y) ∧ x < y)

def separates (e : Key n) (a b c d : Gap n) : Prop :=
  (halfOpenArc e.1 e.2 a ∧ halfOpenArc e.1 e.2 b ∧
    ¬ halfOpenArc e.1 e.2 c ∧ ¬ halfOpenArc e.1 e.2 d) ∨
  (halfOpenArc e.1 e.2 c ∧ halfOpenArc e.1 e.2 d ∧
    ¬ halfOpenArc e.1 e.2 a ∧ ¬ halfOpenArc e.1 e.2 b)

def crossing (a b c d : Gap n) : Prop :=
  (openArc a b c ∧ ¬ openArc a b d) ∨
  (openArc a b d ∧ ¬ openArc a b c)

def predecessor (i : Gap n) : Gap n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def nextGap (i : Gap n) : Gap n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def displayed (s : Finset (Key n)) (a b c d : Gap n) : Prop :=
  ∃ e ∈ s, separates e a b c d

noncomputable def star (g a b : Gap n) : Finset (Key n) := by
  classical
  exact Finset.univ.filter (fun e => nontrivial e ∧
    ((e.1 = g ∧ closedArc a b e.2) ∨ (e.2 = g ∧ closedArc a b e.1)))

noncomputable def addedChord (g h : Gap n) : Finset (Key n) := by
  classical
  exact if nontrivial (key g h) then {key g h} else ∅

structure Theta (n : ℕ) where
  u : Gap n
  v : Gap n
  hybridA : Gap n
  hybridB : Gap n
  chordOrder : u < v
  firstOnArc : halfOpenArc u v hybridA
  secondOnArc : halfOpenArc v u hybridB

def cutOptions (g : Gap n) : Finset (Gap n) :=
  {g, nextGap g}

/-- The two outer paths after cutting at g,h retain their four attached portions. -/
noncomputable def switchSplits (b : Theta n) (g h : Gap n) : Finset (Key n) :=
  star g b.u g ∪ star g g b.v ∪ star h b.v h ∪ star h h b.u ∪ addedChord g h

noncomputable def displayedThetaSplits (b : Theta n) : Finset (Key n) :=
  (cutOptions b.hybridA ×ˢ cutOptions b.hybridB).biUnion
    (fun cut => switchSplits b cut.1 cut.2)

noncomputable def thetaFingerprint (b : Theta n) : Finset (Key n) :=
  (cutOptions b.hybridA).biUnion (fun g => star g b.u b.v) ∪
    (cutOptions b.hybridB).biUnion (fun h => star h b.v b.u) ∪
    (cutOptions b.hybridA ×ˢ cutOptions b.hybridB).biUnion
      (fun cut => addedChord cut.1 cut.2)

noncomputable def cycleSplits (g : Gap n) : Finset (Key n) := by
  classical
  exact Finset.univ.filter (fun e => nontrivial e ∧ (e.1 = g ∨ e.2 = g))

noncomputable def displayedCycleSplits (h : Gap n) : Finset (Key n) :=
  (cutOptions h).biUnion cycleSplits

def boundaryOracle (q : Gap n → Gap n → Gap n → Gap n → Prop)
    (e : Key n) : Prop :=
  q (predecessor e.1) e.2 e.1 (predecessor e.2)

noncomputable def fingerprintRead (q : Gap n → Gap n → Gap n → Gap n → Prop) :
    Finset (Key n) := by
  classical
  exact Finset.univ.filter (fun e => nontrivial e ∧ boundaryOracle q e)

end QuartetBlob
