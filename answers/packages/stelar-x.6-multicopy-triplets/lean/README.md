# Lean draft

Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. The Lake manifest pins the full dependency graph.

| Declaration in `StelarMulticopyChallenge` | Manuscript content |
| --- | --- |
| `different_species_pair_mass` | Theorem 1, the species-level repeated-label correction |
| `different_arms_outside_pair_arm` | Theorem 2, factor for separating the singleton and outgroup arms |
| `weighted_two_branchpoint_count` | Theorem 2, probability weighting when each matching quartet contributes at two branchpoints |
| `modal_orientation_sum` | Theorem 3, strict agreement-score comparison once all triplet modes are correct |

The finite branchpoint identity assumes the graph incidence law. The modal comparison assumes the strict empirical gap. The graph arguments, tagging recurrence, model probabilities, concentration and algorithmic complexity remain at manuscript level. Four proposed proofs are unfinished. Lean and Comparator compilation are deferred.
