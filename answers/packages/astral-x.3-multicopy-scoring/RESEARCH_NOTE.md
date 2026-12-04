# Source and scope

ASTRAL-X, Discussion, p. 40, asks to accept multicopy gene
family trees and account for paralogy, duplication and loss.
Its Methods, §§2.4 and 2.10.6, encode single-copy subtrees and
compute colors by bottom-up addition. Exact-ID and semantic
searches across open, closed and merged PRs found no existing
package implementing a tagged multicopy transfer. The neighboring
ASTRAL-X NNI result in #1795 optimizes a single-copy objective.
[ASTRAL-X preprint](https://doi.org/10.64898/2026.07.31.742122)
[Neighboring PR](https://github.com/vltanh/phylogenetics-open-questions/pull/1795)

- ASTRAL-Pro, Definition 1, requires disjoint child species sets
  at a speciation. Definitions 2–5 define the anchor-indexed
  equivalence classes. Lemmas 2 and 4, Eq. (3), give their
  tripartition weights. Proposition 3 and Theorem 2 concern pure
  GDL with correct tags and roots. The package computes these
  exact weights, using signed LCA events and disjoint eligible
  exterior sets. It makes no new DLCoal consistency claim.
  [ASTRAL-Pro](https://doi.org/10.1093/molbev/msaa139)
- ASTRAL-Pro2, §2, and ASTER implement the established score
  with incremental coloring, taxon placement, NNI and a
  restricted DP. ASTER's `buildTree` uses small-to-large
  descendant set differences at duplication nodes, and
  `multitree.hpp` propagates color changes up the tree.
  The static per-candidate scorer here compiles adjacent-copy
  LCA events without per-node species sets and computes each
  candidate's full weighted sum independently.
  [ASTRAL-Pro2](https://doi.org/10.1093/bioinformatics/btac620)
  [ASTER tagger](https://github.com/chaoszhang/ASTER/blob/ddc3dc6b28b20cecfec18cede8c6247decc82b77/src/astral-pro.cpp)
  [ASTER scorer](https://github.com/chaoszhang/ASTER/blob/ddc3dc6b28b20cecfec18cede8c6247decc82b77/src/multitree.hpp)
- The ASTRAL-Pro multifurcation work in #1169 solves a separate
  problem about unresolved quartets. This adapter accepts
  binary trees, including refinements already tagged by ASTER.
  [Multifurcation PR](https://github.com/vltanh/phylogenetics-open-questions/pull/1169)

The transferred dynamic program optimizes the exact per-locus score
over its supplied species-cluster family. The optional complete-locus
seeding rule has a finite-sample guarantee under correct tags in
the pure GDL model. Native CUDA integration, large-scale search
costs and the effect of incorrect tags remain open.
