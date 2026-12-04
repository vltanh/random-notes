# Direct split recovery from the taxon-index BROOQS matrix

This package partially answers brooqs.4. With short internal coalescent branches, the full taxon F-matrix gives an explicit quadratic approximation to a circular split metric. Each displayed internal split has a first-order scale factor independent of how balanced it is. When each hybrid vertex has a single sampled descendant and the split weights separate from the error bound, the split union, tree of blobs and cycle orders are recovered without a supplied component partition. Hybrids are identified in cycles of size at least five.

The companion spectral rule gives the split of a one-internal-edge tree at every positive length. It also certifies the sign split of the leading centered eigenvector when one weighted split dominates the other split terms and the remainder.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Prior-work audit](SOURCE_AUDIT.md)
- [Python implementation](checks/taxon_splits.py) and [rational verification](checks/verify.py)
- [Lean statements](lean/TaxonSplits/Main.lean) and [Palomar targets](lean/palomar/TaxonSplits/formalization.yaml)
- [Pinned source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The exact implementation requires Python 3.11 or later and no third-party package. Give decode_f a square symmetric F represented as a list of rows, with leaves identified by row numbers. Input Fractions are preserved exactly. The threshold is a supplied isolation-index cutoff satisfying the separation bound in the paper. The output contains the nontrivial cut splits (each coded by its side excluding leaf 0) and the ordered taxon blocks at every inferred cycle, with the hybrid block when available. The cut splits encode the tree of blobs.

    python checks/verify.py

The optional spectral demonstration uses NumPy 2.4.4.

    python checks/replay_spectral.py

The guarantees cover the stated short-edge class and bounded observation errors. Long-branch general identification, unknown tuning without a separation estimate, multiple sampled descendants in a hybrid component and a general purely spectral reconstruction remain open. All seven Lean targets have unfinished proofs. They formalize the matrix and threshold statements with the circular isolation identity supplied as a hypothesis. Network mixture and split-topology bridges are in the manuscript. Lean compilation, Comparator, and independent review are deferred.

Shayesteh Arasti and Siavash Mirarab posed the question. OpenAI Codex derived the formulas and recovery results and drafted the Lean under vltanh's direction.
