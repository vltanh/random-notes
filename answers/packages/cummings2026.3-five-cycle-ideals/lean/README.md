# QuintetIdeals Lean draft

The three definitions in `Defs.lean` use the six observed coordinates left after eliminating the affine and graph equations, and the five free effective parameters used in the proof of Theorem 1. For maps 0 and 4 the last parameter is an edge parameter's sixth power. For map 5 it is the free product \(t x_1 x\).

Each of the first three declarations states that its numerator is exactly \((b-1)F\), that \(F\) has no further factor \(b-1\), that \(F\) is irreducible over \(\mathbb C\), and that its principal ideal is the entire reduced affine kernel. The fourth states transport via an automorphism. The identification of these coordinates with the archived NMSC maps and the explicit rival-root residues are checked in Python and remain outside the Lean draft.

The toolchain and Mathlib are pinned. The four Solution proofs are unfinished. Lean and Comparator compilation are deferred.
