# ECToBlob statistical questions: screened and parked

Date: November 29, 2026. This is a research-selection record, not a new solution claim.

## Repository exclusions

- `ectoblob.3` and `ectoblob.7` were already explicitly screened and parked in
  `origin/research/tinnik-1-neighbornet-false-bridge`, file
  `tinnik.1-neighbornet-false-bridge/RESEARCH_RECORD.md`, under
  “Subsequent question screening: ECToBlob .3 and .7”. The earlier investigation
  established no new result. It could not obtain the complete source manuscript.
  These questions were excluded here under the instruction to avoid previously
  approached questions.
- `ectoblob.2` substantially overlaps the correlated-inheritance work in
  [PR 49](https://github.com/vltanh/phylogenetics-open-questions/pull/49), packaged
  under `tinnik.6`. It was also excluded.
- [PR 59](https://github.com/vltanh/phylogenetics-open-questions/pull/59) already
  treats dependence-safe quartet evidence, e-BH, false-seed control, and a
  current-locus selection-bias example. Generic concentration, multiplicity
  correction, sample splitting, or predictable betting would duplicate that work.
- All-ref path and content searches and a PR search found no existing investigation
  of `ectoblob.6`, beyond its catalogue row. This was the only new route examined.

## Source access

The catalogue records `ectoblob.6` as extending ECToBlob to pairwise distances,
including concatenation-derived or logDet distances, by designing star and
cut-edge-split tests. The full bioRxiv HTML remained inaccessible through the
available retrieval service. Author publication pages list the work; the current
[official ECToBlob vignette](https://cran.r-project.org/web/packages/MSCquartets/vignettes/ECToBlob.html)
documents the existing T1/star workflow, combination of quartet tests, and its
assumption that the initial tree refines the true tree of blobs. No undocumented
claim about the inaccessible manuscript was used.

## Candidate examined: direct determinant-block tests

For a finite alphabet of size q, let F be a population pair-frequency matrix.
Given q independent sites, define a signed statistic H: it is zero unless the
states at each endpoint separately form a permutation of the alphabet; otherwise
it is the product of the two permutation signs. Expanding over the permutations
gives E[H] = q! det(F). Thus two independent q-site blocks give a bounded estimator
of a product of two pair determinants. Randomly selecting and signing one of two
such products gives a ternary statistic with mean proportional to

    det(F_ac) det(F_bd) - det(F_ad) det(F_bc).

At a zero mean, positive and negative outcomes have equal probability. Independent
blocks therefore admit a conditional fair-binomial test after zero outcomes are
discarded. Under positive determinants, equality of these products is equivalent
to the appropriate equality of logDet pair sums; analogous one-sided comparisons
encode an inequality. Standard multiplicity correction would combine these into
tests of star and specified four-point split predicates.

This is an elementary construction examined during the screening. It was not
developed into a new theorem package or claimed as a new general testing method.
In particular, a predicate of population distances is not automatically a predicate
of the network's tree of blobs. Model-specific structural identification and power
are additional obligations. Nonclock pair-marginal obstructions already occur in
the repository's `xu2023.3` package (PR 89).

## Close prior art and decision

1. **Sturma, Drton and Leung (2024), “Testing many constraints in possibly irregular
   models using incomplete U-statistics,” JRSS B 86, 987–1011.**
   [Primary article](https://academic.oup.com/jrsssb/article/86/4/987/7624096).
   It supplies a general testing framework for polynomial equality and inequality
   constraints using unbiased kernels and Gaussian multiplier bootstrap, with
   irregular-point theory. Polynomial-kernel construction and singularity-aware
   testing are existing methods.
2. **Barnhill et al. (2025), “Methodological considerations for semialgebraic
   hypothesis testing with incomplete U-statistics.”**
   [Primary manuscript](https://arxiv.org/html/2507.13531v1), especially Sections
   2.3, 3.4.4 and 4. It applies this methodology directly to phylogenetic models,
   examines kernel construction and constraint choice, and uses
   intersection–union decomposition. A generic phylogenetic specialization would
   not be a new contribution.
3. **Andrew McCormack, “On the Existence of Unbiased Hypothesis Tests: An Algebraic
   Approach.”** [Primary manuscript](https://arxiv.org/html/2506.08259v1), Sections
   3–6. It gives constructive exact tests for discrete polynomial hypotheses and
   relates their existence and minimum sample size to separating polynomials.
   Consequently, merely obtaining a finite-sample exact test of a polynomial
   equality is not a new existence result.
4. **PHYLIP DNAINVAR documentation.**
   [Author-distributed software documentation](https://csbf.stanford.edu/phylip/dnainvar.html).
   The documented method already uses exact binomial tests for linear phylogenetic
   invariants. Conditional-binomial calibration itself is not new.

The screening found no clearly distinct, sufficiently strong new theorem within
its time budget. The determinant-block specialization was therefore parked,
rather than packaged as a novel answer. This does **not** assert that `ectoblob.6`
is solved in the literature. What remains useful is a model-specific logDet or
other-distance test with proved structural interpretation, competitive power,
and an actual ECToBlob reconstruction guarantee beyond the existing general
semialgebraic testing machinery. Full source access is also needed before any
claim to close the authors' precise request.

No Lean proof, Palomar target, paper, or PR was created for this screen. The
available review time was redirected to independent review of the other agents'
substantive candidate results.
