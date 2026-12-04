# Verification

The checker computes full orders from root-to-leaf paths and compares them with a literal reflexive, transitive, cross-consistent saturation. It checks raw return reachability against actual LCA equality. It also reconstructs the input trees from explicit orders and solves them again.

Recorded checks cover 508 trees, 15,803 raw comparisons, 190 strictly smaller subsets, and ten reticulate pair-cluster instances. Tree fixtures include every unordered rooted tree shape with no unary vertices through eight leaves, three trees with unary vertices, and 100 seeded random multifurcating trees on up to 18 leaves. For one to three leaves the checker exhausts subsets smaller than the proposed optimum, omitting redundant diagonal reflexivities.

The manuscript PDF was rendered from the checked-in TeX. The six matching Lean statements cover the wide-target lower bound, the full predecessor criterion, optimality and attainability for trees and for the pair-cluster family. All six proofs are marked with `sorry`. The draft encodes trees by their leaf-cluster hierarchies and expresses the source's plus closure, with the source's classical closure equivalence invoked in the paper. Lean and Comparator were deferred.
