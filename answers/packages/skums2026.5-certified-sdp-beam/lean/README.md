# SDPBeam Lean draft

The toolchain and Mathlib are pinned in the project files. The four Challenge and Solution interfaces match. Each Solution proof is unfinished and marked `sorry`. Lean and Comparator compilation are deferred.

| Lean declaration | Manuscript bridge |
| --- | --- |
| `cherry_contraction_cost` | Lemma 1 after reindexing the leaves following contraction. The relative path weight factors are encoded explicitly in the two sums. |
| `sorted_row_floor` | Proposition 2 for a row indexed in increasing distance order. The weight sums and partial-sum caps are hypotheses. |
| `disjoint_cherries_strengthen_floor` | Proposition 3's summation step given the four distinct endpoints of two actual cherries and their row upgrades. The manuscript derives their existence and takes the minimum over pairs. |
| `certified_frontier_interval` | Theorem 4 given branch coverage and finite lower bounds. The manuscript proves coverage from the graph search and handles empty families and untruncated exhaustion. |

The complexity analyses, definitions of tree path length and feasible SDP lifts, and solver interface remain in the manuscript and prototype.
