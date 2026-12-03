# Consistent network estimation from ordered blocks and logDet triples

A partial answer to `warnow2025.3` covering two routes.

- In the Francis–Moulton recombination–mutation model, a bounded block
  law identifies a rooted binary tree-child network whose root has no
  reticulation child, with unknown reticulation count and mutation and
  switching probabilities. A finite-grid estimator from overlapping
  block frequencies is pointwise consistent for $0<p<1$ with
  $p\ne 1/2$, and recovers $p$ when there is a reticulation.
- In the Allman–Baños–Rhodes mixture of coalescent mixtures model, a
  pooled determinant estimator recovers the rooted level-1 quotient
  of their Theorem 1 for generic inheritance probabilities. There is
  a finite-sample bound and eventual almost-sure recovery with
  independent bounded loci and arbitrary dependence within each locus.
  The quotient contracts 2- and 3-cycles and drops directions in
  4-cycles. The rooted LSA and directions in larger cycles are retained.

The [TeX](docs/paper.tex) and [PDF](docs/paper.pdf) give the estimators,
hypotheses and proofs. The Gross et al. full site-pattern route and the
Xu–Ané displayed-tree path-length route remain open in this package.
Related catalogue work covers the population triple reduction for NANUQ
and finite-sample stability for the distinct logDet neighbor-joining
target. [NANUQ prior work](https://github.com/vltanh/phylogenetics-open-questions/pull/1207)
[Neighbor joining prior work](https://github.com/vltanh/phylogenetics-open-questions/pull/556)

Run `python checks/verify.py` for exact checks of the emission match
probabilities, tensor transition eigenvalues, and thresholded triple
calls and determinant examples.

## Lean and Palomar

The [standalone source archive](submission.zip) includes the manuscript,
pinned Lake project, Challenge, Solution, Comparator, metadata and exact
checks. The repository copy is in [lean/](lean/). Lean compilation and
Comparator were deferred. See [proof inventory](docs/REPORT.md) and
[credits](docs/CREDITS.md).
