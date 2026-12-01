# Selection, prior-work and source audit

## Status and scope

Catalogue question `frohn2026.1`: **Partial**. Scoped result: **Claimed** exact population classification, pairwise collision and calibrated local certificates, with the expanded parity promise stated explicitly. No global DC reconstruction theorem, larger/multiple-blob theorem or ILS extension is claimed.

The coordinating agent screened existing question directories and PRs for the exact identifier and found no earlier attempt. Targeted public searches on 29 November 2026 did not locate this phase classification or a correction to the source. This is a bounded search, not an exhaustive novelty certification. Binary recoding, strong lumpability and Hoeffding concentration are established background and are not presented as novel results.

## Original intended route and why it changed

The source discussion asks to extend the CFN analysis to JC/K2P/K3P or ILS. A fixed nontrivial character of the Klein four group lumps a K3 kernel to a binary kernel with the same inheritance mixture and no loss of columns. Continuous-time characters have positive fidelities. We first examined this transfer route, but it would inherit the base estimator's defects and would otherwise be standard lumpability.

Reading the actual Algorithm 2 revealed a stricter prerequisite: it labels a true positive four-cycle as a tree on an open parameter region. We therefore stopped the unconditional transfer route and developed the complete four-cycle decision region plus a safe local calibration. The original authors' model-extension goal remains open globally.

## Source verification

Primary source: Frohn, Holtgrefe, van Iersel, Jones and Kelk, *Bounds on the Sequence Length Sufficient to Reconstruct Binary Level-1 Phylogenetic Networks Under the CFN Model* (2026), doi:10.1007/s00026-026-00830-0.

- Published article: https://link.springer.com/article/10.1007/s00026-026-00830-0
- Published PDF: https://link.springer.com/content/pdf/10.1007/s00026-026-00830-0.pdf
- Author preprint: https://arxiv.org/html/2511.22736v2

The published Algorithm 2 image and PDF p. 22 were independently checked. It sorts four-point sums, compares consecutive gaps, returns the singleton associated with the smallest sum when the first gap is larger, and inserts all three trivial profiles at equality. The published text and arXiv v2 agree.

The root is an LSA network. In the rational rooted witness, split AB fidelity 1/2 as 2/3 times 3/4, with every other cycle and pendant fidelity 1/2 and inheritance 1/10. Every rooted mutation probability is strictly between 0 and 1/2. Independent root-state enumeration recovers all 16 leaf-pattern probabilities, minimum 47/1024 and total 1. The six actual correlations are 1/8,1/16,37/320,1/8,1/16,13/320. At width 49/100 the quartet is included; the maximum population Hamming proportion is 307/640.

The source's auxiliary s(e) exists at fixed parameters; it does not impose a fixed inheritance balance restriction. In the semi-directed all-fidelity 1/2 example, s=4 gives 4/35=1/9+1/315 for the first branch. The complement uses the unbounded second branch. Inequality (5) eventually holds as k grows because its right side tends to zero. Thus the small inheritance probability is not excluded by an eventual sample-size condition.

The precise statistical conflict is with Proposition 5.4's local exponentially vanishing error bound. The actual classifier instead approaches a strict wrong-tree decision. The fixed-n counterexample is not used by itself to assert a global n→∞ result.

## Ancillary proof diagnostics

Section 2.2 replaces the corrected distance of a per-site mixture by the arithmetic mixture of displayed-tree distances. The correct limit is minus one half the logarithm of the mixture of fidelities. The primary result does not rely merely on this proof discrepancy: it evaluates the actual site law and actual algorithmic branch.

Even the ideal weighted additive-distance mixture can be in the tree phase. With all four cycle lengths equal to ℓ and inheritance 1/10, its three sums, after removing a common pendant term, are 3.8ℓ,2.2ℓ,4ℓ. The sorted gaps are 1.6ℓ and 0.2ℓ. Appendix B's WLOG reorientation replaces the inheritance by 9/10; then its ratio L=9 cannot satisfy Eq. 18's right side, which is always below 2. This is an ancillary algebra diagnostic. We do not assert that the artificial matrix d=D is an exact finite-alignment realization or package it as a separate counterexample theorem.

## Calibration boundary

A small estimated minor gap cannot certify a tree. A positive four-cycle can have tiny inheritance and tiny minor gap while retaining a large top gap. The implementation therefore reports only a positive cycle certificate or an inconclusive outcome. Tree topology recovery is conditional on an actual ordinary tree and an explicit top-gap margin.

The deterministic local estimates and finite conditional union-bound transfer are in Lean. The six iid Hoeffding tail premises are cited external background. One fixed DNA projection has six pairs; adaptively examining all three projections requires joint calibration, e.g. the elementary factor 36 rather than 12.

## Earlier work retained as background

Vera-Ruiz, Lau, Robinson and Jermiin (2014), *Statistical tests to identify appropriate types of nucleotide sequence recoding in molecular phylogenetics*, doi:10.1186/1471-2105-15-S2-S8, explicitly studies Markov lumpability in recoding. Thuillard and Fraix-Burnet (2015), doi:10.4137/EBO.S28158, discusses other binary-state reductions for phylogenies. Neither is claimed as an original contribution here.

## Pairwise collision and known invariants

An exact positive triangle/four-cycle pair has the same six population pairwise distributions and different displayed quartet profiles. The triangle has two leaves below its hybrid. Their fourth sign moments differ, so this is a pair-summary obstruction, not full-sequence nonidentifiability. The literal laws, rational root splits, all 24 pair cells and displayed-tree topology reductions were independently checked.

The fourth-moment sunlet identity is known: Cummings, Gross, Hollering, Martin and Nometa, *The Pfaffian Structure of CFN Phylogenetic Networks*, DOI 10.1007/s00285-025-02330-w, gives the relevant Fourier relations (arXiv:2312.07450v2, Examples 2.8/3.2). It is credited background and re-verified here for a concrete calibrated certificate. Currie et al., arXiv:2606.26673, treats full-distribution JC triangle orientation; the present narrow claim concerns pairwise summaries. No first-ever network nonidentifiability or invariant discovery claim is made.

The parity score is positive on a positive four-cycle and nonpositive on ordinary trees and triangles with a hybrid-descendant cherry. It certifies type at an observed margin `6η`, with detection guaranteed at true margin `12η`. The omitted pairing additionally requires the observed pair-gap certificate `>8η`. The calculator keeps these outcomes separate.

## Final full-CFN collision family

A distinct final construction realizes every strictly positive four-leaf CFN star as two all-positive triangle networks with different singleton quartet profiles. The complete site laws, and thus every finite iid alignment likelihood, agree. A generic finite normalized common-law lemma gives a worst-member error lower bound of `1/2`. The exact scalar star criterion is `a=e²UV`, with `U=γab+(1−γ)c`, `V=γb+(1−γ)ac`.

This is a nongeneric CFN obstruction. It is separate from the triangle/four-cycle pairwise collision and does not assert equality of JC full laws. Matsen and Steel (2007), DOI 10.1080/10635150701627304, established exact CFN mixture mimicking; the present contribution is the explicit positive shared-parameter network realization and its application to the source model. The full-law equality is preserved by common conditional extensions, including common subtree attachment; that graph argument is documented in prose, outside the Lean graph boundary.

The final proof inventory is frozen. No further extensions are planned in this question directory.

## Remaining open

- A valid global sequence-length theorem on a suitably restricted or generic identifiable class, or for a weaker target; unrestricted positive CFN profile recovery is obstructed.
- Local laws from multiple blobs or small-blob arrangements beyond the explicitly modeled triangle/cherry family.
- Confidence allocation and informative-quartet selection across larger networks.
- General unprojected K2P/K3P distance behavior and incomplete lineage sorting.
- Kernel checking, human expert review, and original-author feedback.
