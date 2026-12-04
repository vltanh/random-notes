# Lean draft

Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. The Lake manifest pins the resolved dependencies.

| Declaration in `OrchardMuChallenge` | Corresponding assertion of Theorem 1 |
| --- | --- |
| `valid_network_pair` | Exact DAG degree, taxon, and stack-free conditions |
| `complete_orchard_certificates` | Both explicit ordered cherry-picking sequences are legal and complete |
| `vertexwise_path_counts` | Every vertex's path counts agree for all seven labels |
| `distinguish_fixed_leaf_parents` | No leaf-fixing directed graph isomorphism |

The fixed vertex numbering is root, sL, sR, sAC, sXY, u, pA, pC, pXY, pX, pY, X, Y, x, y, A, B, C, a, b, c, d, e, f, g, in that order starting at zero. On the finite DAG the vertex count bounds the path lengths. Equality under the common numbering yields equality of the ordinary multiset. The exponential graft extension remains at manuscript level. Four proofs are unfinished in the proposed Solution. Lean compilation and Comparator are deferred.
