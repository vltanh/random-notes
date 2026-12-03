# Manuscript and Lean statement map

| Manuscript | Declaration | Open work |
| --- | --- | --- |
| Theorem 1 | `RMNetworkChallenge.blockIdentifies` | Formalize Francis–Moulton switchings and distinct spanning trees, positive tree-metric uniqueness, and the state count and law identification of Alexandrovich–Holzmann–Leister. Prove the common scale and diagonal-entry reconstruction. |
| Section 3, candidate enumeration | `RMNetworkChallenge.finiteCandidates` | Count vertices and reticulations in the degree-coded graph, transport valid networks to bounded encodings, and enumerate them. |
| Theorem 2, statistical consistency | `RMNetworkChallenge.gridConsistent` | Give the overlapping-window covariance bound, compact positive separation and quantitative grid approximation, then prove convergence of the finite success mass. |
| Theorem 2, evaluation count | `RMNetworkChallenge.evaluationBound` | Prove the product bound on topology, stage and grid-pair evaluations. The manuscript gives the bit cost of a fixed-dimensional evaluation. |
| Theorem 3, determinant sensitivity | `RMNetworkChallenge.detError` | Formalize the Hadamard and arithmetic–geometric mean row bound, then integrate the cofactor derivative along the segment of probability tables. |
| Theorem 3, finite sample | `RMNetworkChallenge.finiteRecovery` | Prove the independent-locus count bound, the ordered-pair cardinality and the entry-to-triple perturbation argument. |
| Theorem 3, almost-sure recovery | `RMNetworkChallenge.strongRecovery` | Bound the effective count and tolerance, show the failure probabilities summable and apply the first Borel–Cantelli lemma. |

The formal draft uses directed arc sets on $2n+2r-1$ vertices. The parent
map names the two incoming arcs at every named reticulation. Each switching
keeps every vertex and removes the unselected incoming arc. The law sums
over every internal state assignment and takes the uniform sum over the
initial hidden switching. Two candidate records are compared up to
directed isomorphism preserving leaf labels, regardless of vertex names,
parent order or reticulation indices. The observation alphabet consists
of complete leaf patterns. Grid probabilities are exact reals in the
statements, restricted to rational coordinates by an explicit grid.

For Theorem 3 the draft defines pooled empirical matrices from complete
leaf patterns grouped into independent loci, with fixed sizes in
$[1,B]$. The code implements the same rational tolerance rule through
the real value of its integer ceiling. A lower bound on nonzero
determinant differences represents the manuscript's minimum gap. The
source population key and the decoder's correctness on that key are
explicit hypotheses. The draft does not yet formalize the underlying
GTR coalescent parameterization, the boundary-polynomial genericity
argument, the topology table construction or its running time. The
manuscript supplies those reductions and the proof under the exact
hypotheses of Allman–Baños–Rhodes.

There are seven unfinished library proofs. The Challenge contains its
seven intentional holes. The exact checks cover the elementary formulas,
threshold stability examples and effective count inequality. Lean
elaboration, kernel verification, Comparator and independent
statement review were deferred.
