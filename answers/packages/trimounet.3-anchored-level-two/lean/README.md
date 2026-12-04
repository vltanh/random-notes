# Lean draft

Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. The Lake manifest pins resolved dependencies.

| Theorem in `LevelTwoMarkersChallenge` | Manuscript content |
| --- | --- |
| `projection_preserves_arc_concatenation` | Theorem 1, restricting an arc side retains the order of surviving attachments |
| `omitted_adjacent_swap_is_invisible` | Proposition 3, filtering a side list omitting either swapped taxon does not distinguish the order |
| `all_adjacent_comparisons_fix_permutation` | Partial-order criterion in Section 3 when every adjacent comparison is available |
| `query_cover_requires_pairs` | Proposition 3, at most six unordered pairs per four-taxon marker |

At the statement level a marker is represented by the filter on its arc-side list. The graph restriction proof for all generators, seed discovery and finite probability calculation remain at manuscript level. Four proofs are unfinished and Lean and Comparator compilation are deferred.
