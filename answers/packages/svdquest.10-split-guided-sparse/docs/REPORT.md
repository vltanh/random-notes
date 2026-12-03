# Draft formalization inventory

The library represents a binary tree by its nontrivial compatible split system of size (n-3), pointing each side away from a fixed anchor. A restriction to a four-set returns an unordered pair of two-sets when defined. The trace records the exact input support and label at every deletion.

| Declaration | Manuscript correspondence |
| --- | --- |
| `anchorWitness` | Section 1, an incompatible pair forces two different resolutions on an anchored transversal. |
| `binaryMaximal` | Theorem 1, maximality without assuming a maximal compatible set in the definition. |
| `exactAdaptive` | Theorem 1, existence of a trace, terminal agreement, distinct queries, adaptive budget and unique unit-weight optimum. |
| `transversalMargin` | Theorem 3, the nonadaptive score comparison with errors and erasures. |
| `firstError` | Theorem 4, bounding first deviation on the deterministic exact-answer path. |
| `confidenceContains` | Section 3, score envelopes retain a population minimizer under the stated tolerance. |

All six library proofs use `sorry`. The adaptive lower bound, alignment score Lipschitz argument and concentration computation, and construction runtime estimates are in the manuscript. The Palomar Challenge repeats the theorem statements and the Solution refers to the draft library. Lean elaboration and Comparator compilation were deferred.
