# Source and scope

The March 3, 2026 SplitAligner preprint, §4.4, lines 375–394, defines
a gene-specific projection of the species split set, with structural
absence, fusion and topology-induced absence. Section 4.5, lines
421–430, gives the fixed-taxon bookkeeping identity between missing
reference splits and unmapped gene splits. Section 6, p. 23, lines
528–530, asks to use the alternative splits to characterize support
around discordant internodes, including three-taxon conflicts.
[Preprint](https://doi.org/10.64898/2026.02.24.707838)

The native code now ships the raw ingredients. At commit
`8f2a3f2c0d42b6eac960f83ce877a1f5f3754a5d`, free full or support
scope exports gene-keyed `reference_absent` and `gene_unmatched` records
in `unmatched.jsonl`, with a projection ledger and taxon masks in
`coverage.jsonl`. The CLI example verifies unmatched counts for a
changed quartet, and its Python counting example tallies absent
reference coordinates. The package implements the downstream behavior
on these exports. It works in both scopes, distinguishes split
frequencies from quartet frequencies, and reports exact tie or
unresolved counts.
[Native output documentation](https://github.com/wujiaqi06/SplitAligner/blob/8f2a3f2c0d42b6eac960f83ce877a1f5f3754a5d/fast/docs/OUTPUT.md)
[Native quartet test](https://github.com/wujiaqi06/SplitAligner/blob/8f2a3f2c0d42b6eac960f83ce877a1f5f3754a5d/fast/tests/test_quartet_example.py)

Exact ID and semantic searches across open and closed PRs found no
prior answer. Related primary work establishes the metrics. The draft
establishes which parts of the proposed split data can compute them.

- Minh, Hahn and Lanfear, Gene Concordance Factor, pp. 2728–2729,
  condition on the presence of at least one leaf in each incident
  block. Their two gene discordance factors test the two whole
  alternative splits. The package uses the same decisive criterion
  and preserves the residual class.
  [Primary paper](https://doi.org/10.1093/molbev/msaa106)
- Salichos, Stamatakis and Rokas, Methods, pp. 1263–1265, use frequencies
  of bipartitions incompatible with a reference split for IC and ICA.
  A pooled histogram is enough for such split frequency summaries.
  Quartet-based summaries require overlaps among witnesses in the same
  gene, which the example shows cannot always be reconstructed.
  [Primary paper](https://doi.org/10.1093/molbev/msu061)
- Sayyari and Mirarab, Methods, pp. 1656–1658 and Eq. (7), efficiently
  count four-block induced quartets directly from gene trees. The
  alternative quartet equivalence and the compressed counting procedure
  here instead use just the retained SplitAligner edge families and the
  ledger that describes matched reference splits for unresolved genes.
  [Primary paper](https://doi.org/10.1093/molbev/msw079)

The accounting theorem uses distinct nontrivial projected split
coordinates, so a fused group is counted once. Binary genes give
the reference quartet profile by subtraction. An unresolved gene needs
the reference-absence data to separate lack of resolution from
concordance. The method reports split and quartet evidence from the input
topologies. No population process is assumed or inferred.
