# Source and earlier work

Skums's Section 2.4 describes the native choice of an L-matching of cherries, replacement by parents and averaging of the corresponding dissimilarity rows and columns. Section 4(ii) explicitly asks to reuse models, warm-start repeated SDP solves and adapt stop tolerances to rounding quality. The source program uses YALMIP with MOSEK 11.1. The draft uses the native equations (9)–(32) and both journal objective conventions. [Skums (2026)](https://doi.org/10.1093/bioinformatics/btag591)

Cherry contraction and exact dyadic BME averaging already appear in BME polytope work and agglomerative algorithms. The novel transfer here applies to fractional depth distributions and the SDP matrices themselves. It accounts for the equal-height-cap case with tightened McCormick bounds on the contracted parents, and carries the preceding package's cuts by explicit identities. [Catanzaro–Pesenti–Wolsey (2020), Proposition 13, pp. 31–32](https://doi.org/10.1016/j.disopt.2020.100570), [companion cut draft](https://github.com/vltanh/phylogenetics-open-questions/pull/1885)

The balanced-cap construction produces a feasible primal point for a solver that accepts one. The documented standard MOSEK interior-point workflow uses cold starts. The draft's lower-bound reuse and certified stopping apply outside the solver and require only verified bounds and cap-compatible rounded trees. The draft leaves stopwatch comparisons, general feasible shrinking starts and reproducing the native rounding decisions open. [MOSEK technical FAQ, §3.7](https://docs.mosek.com/latest/faq/faq.html#can-the-mosek-interior-point-optimizers-be-hot-started)

Exact and semantic local and all-state searches found no existing answer on native lifted-state transfer for this question.
