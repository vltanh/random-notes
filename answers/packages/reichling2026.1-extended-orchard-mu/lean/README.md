# Lean draft

The standalone project pins Lean v4.37.0-rc1 and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Lake manifest pins the resolved dependency graph.

| Declaration in `WeightedOrchardMuChallenge` | Corresponding manuscript content |
| --- | --- |
| `terminal_reticulation_weight` | Lemma 1, the immediate parent of a reticulation leaf has one counted endpoint and weighted count equal to indegree minus one |
| `retained_endpoint_weight_loss` | Lemma 2, the adjusted contribution of a surviving endpoint |
| `same_reduction_same_encoding` | Lemmas 1–2 and the cherry rule, equal encodings support the same reduced multiset |
| `strong_orchard_encoding` | Theorem 3, one orchard and any semi-binary competitor with equal rows are isomorphic on fixed labels |

The finite graph model counts paths up to vertex cardinality, enough for every path in a DAG. It has a tree-parent reduction for ordinary and reticulated cherries and a singleton terminal network. The optional omission of root bits for binary roots and the unchanged encoding counterexample remain in the manuscript. Four proposed proofs are unfinished. Lean and Comparator compilation are deferred.
