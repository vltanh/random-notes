# Review: path-attachment fibres and reticulation complexity

Date: November 29, 2026 (client timezone; November 30 UTC). Mathematical and source review only; no Lean compilation,
kernel replay, Comparator, NanoDa, or external review was performed.

## Review role

I independently reviewed the metric agent's proposed family, inverse-distance
calculation, feasibility criterion, minimum-site formula, and atom-refinement
argument. To close concrete formal-coverage gaps found during that review, I then
co-implemented `NetworkCount`, `Physical`, `Routing`, `LadderRouting`, and
`AtomLadder`. The root agent separately reviewed that network bridge. This is not
a claim that my own contributed files received an independent kernel check.

## Mathematical findings

The characterization is sound for the stated family: a supplied positive metric
caterpillar/path backbone, a supplied additional taxon, strict interior source
positions, a finite binary directed mixing graph with no return to the backbone,
positive fixed substitution lengths, and independent displayed-tree parental
choices. It is not a claim about an arbitrary unknown network, a molecular-clock
model, tree-child networks, the network coalescent, or sequence inference.

1. **Routing reduction.** A single backward lineage from the added taxon chooses
   one source. The conditional route length may depend on that source; independence
   of position and route length is unnecessary. Linearity gives
   `f_i = E[H] + E[|P-t_i|]`. This applies to arbitrary internal branching and
   reticulation sharing because the graph is finite and acyclic. Unused parental
   choices in a displayed tree do not affect the selected route or base-base
   distances.
2. **Complete observable fibre.** Every attachment inside a gap transfers
   barycentrically to its two endpoints. The atom's original weight and position
   are recovered from its two positive endpoint contributions. Consecutive slopes
   of the aggregate potential determine all canonical masses; the endpoint sum
   determines the mean off-backbone length. Equality of these coordinates is both
   necessary and sufficient for equality of all observed profile entries.
3. **Strict feasibility.** An isolated positive canonical mass cannot receive a
   contribution from an interior source. Conversely, adjacent positive edges cover
   the support exactly when there is no isolated mass. Dividing each knot mass
   among its chosen incident edges gives positive endpoint contributions and hence
   actual interior source positions. The separate raw-vector sufficiency theorem
   avoids assuming a successful positive-run extractor.
4. **Exact minimum.** For a positive run of length r, alternating marked knots
   require at least ceil(r/2) sources: one gap can touch at most one marked knot.
   The selected edges with offsets `min(2j,r-2)` attain this bound, including odd
   runs. Zero entries force separation between runs, so the lower bounds add.
   Distinct selected gaps give distinct physical source positions.
5. **Graph lower bound.** Counting actual incoming and outgoing arcs gives
   `r+1=k+b`, where k counts boundary sources, b ordinary binary branch vertices,
   and r reticulations. The routing support can be smaller than k; that only
   strengthens the needed lower bound. No assertion that every source is used is
   needed to deduce the profile lower bound.
6. **Positive ladder.** The actual ranked ladder has k sources, k-1 binary
   reticulations, one sink, and no ordinary branch nodes off the backbone. Prefix
   ratios give each source its prescribed positive probability. With epsilon
   `c/(k+1)`, source heights are zero, merger heights are `2 epsilon`,
   `3 epsilon`, ..., `k epsilon`, and the sink height is c. Taking each arc length
   as its endpoint-height difference makes every arc positive and every complete
   source-to-sink route exactly c. This is the paper's stated length construction.
7. **Upward spectrum.** Splitting one optimal atom into m atoms with equal total
   weights and distinct balanced barycentric perturbations preserves its left and
   right contributions. The perturbation bound keeps every new contribution
   positive. No unchanged optimal source lies in the same gap. Thus all new sites
   are distinct and give every site count at least K; the actual ladder yields
   every reticulation count at least K-1.

I found no mathematical counterexample to those scoped claims. The minimum is
within this fixed-backbone attachment family; it is not a lower bound over all
networks compatible with the distance matrix.

## Coverage gaps identified and addressed

- The initial finite-law modules described positive endpoint contributions but
  did not explicitly invert an arbitrary physical source. `physicalAtom_spec`
  now proves that inverse, including positivity, weight, and exact position.
- The initial graph lower bound could have been reduced to scalar degree
  arithmetic. `binary_degree_count` instead proves double counting for a literal
  finite adjacency relation; the actual ladder has explicit predecessor and
  successor descriptions, binary degrees, and increasing vertex ranks.
- A distance law could otherwise have appeared as a model assumption. `RankedStep`
  records actual earlier parents, lengths, and parental probabilities. `dagRoute`
  is a terminating expansion of those data. Normalization, positive supported
  weights, the expectation identity, and source-support containment are proved
  from the recursion. `dag_attachment_law` converts that law into the atom model.
- A scalar prefix-probability identity alone would not realize a graph. The
  explicit `ladderProgram` connects those ratios and positive height differences
  to the literal ranked ladder. `weighted_ladder_realization` and
  `weighted_ladder_constant_length` prove its actual law, degree counts, and
  common route length.
- `atom_ladder_realizes` supplies an actual `NetworkWitness` for any positive
  normalized distinct atom law. Its observation field is proved using the actual
  routed source probabilities and an explicit finite-sum reindexing. The
  final minimum/spectrum wrapper invokes this theorem rather than stopping at an
  abstract atom law.
- The nonessential statement that the whole construction has one nontrivial
  blob was removed from the numbered graph proposition: a biconnectedness
  predicate was not encoded and is unnecessary for the reticulation result.

## Remaining representation boundaries

The formal network input is already ranked; converting an externally supplied
DAG to a topological ranking is standard graph preprocessing, not a proved parser.
The fixed caterpillar's usual path metric and insertion of the source subdivision
vertices are the declared model interpretation. The code explicitly verifies
the internal mixing graph and strict distinct source coordinates; it does not
formalize a general phylogenetic graph library or arbitrary network equivalence.

The Lean knot input is an increasing function on natural numbers, used only up to
the final anchor. A finite strictly increasing list admits such an extension.
Maximal-run extraction and JSON parsing are executable operations; the run
certificate, raw feasibility criterion, and exact optimum are separate formal
statements. No statistical calibration for deciding whether a measured canonical
mass is exactly zero is claimed.

## Source-review corrections

The root and this reviewer checked definitions against the matching Mathlib
v4.37.0-rc1 source where needed. Corrections included noncomputable sections,
removal of a duplicate namespace end, an explicit strong-induction interface for
DAG support containment, and a separate all-route-length theorem to match the
paper's claim rather than only its expectation. These are source reviews, not
evidence of successful elaboration or kernel verification.

## Final end-to-end wrapper review

I reviewed `Spectrum.lean` after integration. `network_feasibility_iff` obtains
an actual positive ranked binary witness from raw canonical nonnegativity,
no-isolated-mass, and positive stem conditions, using all positive edges rather
than assuming a run-extraction result. `network_witness_minimum_lower` unfolds
an arbitrary supplied network witness into its supported source law, invokes
the proved decoded lower bound, and then uses the actual graph degree count.
`network_reticulation_spectrum` chooses `m=r+2-K`, refines one optimal atom,
proves the resulting cardinality minus one is exactly r, and invokes the actual
weighted ladder theorem. No desired graph conclusion is supplied as a theorem
hypothesis. I found no new mathematical or obvious source-level defect in that
chain. The root agent also checked the API-sensitive finite-sum reindexing in
`AtomLadder` against the pinned Mathlib source.

The final declaration map and generated Challenge/Solution files remain subject
to the package maintainer's final static audit. Any final report should retain
**Question: Partial; scoped results: Claimed** and the explicit no-compilation
qualification.
