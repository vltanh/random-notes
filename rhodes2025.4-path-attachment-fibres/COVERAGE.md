# Paper, model, and Lean coverage

**Question: Partial. Scoped results: Claimed.** The declarations below are
source-reviewed proof drafts. Lean, its kernel, `#print axioms`, Comparator,
and NanoDa have not been run. A source scan is not a kernel certificate.

All library declarations are in `PathAttachment`. The independently stated
Palomar targets are in `PathAttachmentChallenge`; they import Mathlib only.
The Solution imports the proof library and never the Challenge.

## Literal model objects

| Paper object | Lean object and interpretation |
| --- | --- |
| Finite positive source law in open backbone gaps | `Atom`, `Atom.Positive`, `Atom.point`, `Valid`: an actual edge index and two positive endpoint contributions. |
| Physical probability and position | `physicalAtom`, `physicalAtom_spec`, `atom_point_interior`, `atom_physical_distance`: both directions of the barycentric encoding. |
| Observed corrected distances | `profile`; `Route.distance` for a computed route law; `networkProfile` for a literal ranked DAG. |
| Canonical endpoint masses and slope inversion | `mass`, `rawSlope`, `decode`, `decodedStem`. |
| Positive-run decomposition | `RunSystem`: starts, lengths, bounds, separated intervals, nonnegative entries, and exact positive support. No minimum or identifiability conclusion is a field. |
| Matching primal and dual witnesses | `RunSystem.edges`, `RunSystem.marks`, `Covers`, `Separated`, `coverAtom`. |
| Actual directed mixing graph | `RankedStep` lists lower-index parents and lengths/probabilities; `dagArc` is its actual adjacency relation. `BinaryDegrees` computes in/out degrees from adjacency. |
| Independent-parent marginal route | `dagRoute` recursively expands the ranked graph into `Route.source`, `Route.pass`, and `Route.mix`; it is not supplied as an assumed mixture identity. |
| Realizing network | `NetworkWitness` contains the actual ranked program, graph degrees, unique sink, strict distinct source positions, and the route-computed profile. `NetworkRealizes` is existence of this object. |
| Positive ladder | `ladderProgram` and `ladderArc`: explicit finite vertices and arcs, prefix-sum probabilities, strictly increasing length potentials. |

The formal backbone is the ordered metric anchor path with supplied pendant
corrections. It does not encode an independent general graph theory of
caterpillars or a universal graph-gluing operation. The fixed caterpillar
interpretation, including endpoint base leaves and positive subdivisions,
is explained in the paper's model. All lower-bound graphs and all realizing
mixing graphs are nevertheless actual finite directed graphs; the main
result is not replaced by an assumed distance-law interface.

## Numbered paper statements

| Paper statement | Declarations | Exact content |
| --- | --- | --- |
| Proposition 1: routing reduction | `route_mass_total`, `route_mass_pos_iff`, `route_distance_formula`, `dag_route_valid`, `dag_route_sites_source`, `dag_route_mean_pos`, `dag_route_source_bound`, `dag_attachment_law` | Normalization, positivity, the exact expectation, strict positive mean at a nonsource, actual source support, and conversion to a physical atom law are proved from the recursive graph. |
| Theorem 2: complete fibre coordinates | `recover_first`, `recover_internal`, `recover_last`, `recover_stem`, `same_profile_iff`, `recover_decode`, `reconstruct_profile` | Canonical slopes, all finite masses, stem recovery, both directions of equality of profiles, and raw-input reconstruction. |
| Theorem 3: raw feasibility | `no_isolated_mass`, `all_positive_edges_cover`, `raw_profile_realization`, `raw_profile_necessity`, `network_feasibility_iff` | No isolated positive mass is necessary; using all positive adjacent edges constructs a normalized law directly. Positive mean length is included at the network level. No run-extraction hypothesis is used for raw feasibility. |
| Theorem 3: exact site minimum | `separated_lower_bound`, `run_marks_separated`, `run_covers`, `run_cardinalities`, `run_minimum_sites`, `decoded_optimum`, `cover_sites_injective` | The supplied canonical interval representation yields explicit matching certificates, a normalized realizing law, a universal lower bound, and distinct physical positions. |
| Proposition 4: degree balance | `degree_sum_balance`, `binary_degree_count`, `one_sink_reticulation_count` | Actual adjacency double counting gives `r + 1 = k + b`, equivalent to the paper's identity. |
| Proposition 4: positive realization | `ladder_binary_degrees`, `ladder_acyclic`, `weighted_ladder_realization`, `weighted_ladder_constant_length`, `atom_ladder_realizes` | The literal binary ladder has the required count, strictly positive edge lengths and parental probabilities, the prescribed atom law/profile, and constant complete-route length. |
| Theorem 5: exact reticulation spectrum | `network_reticulation_minimum_lower`, `refined_weight`, `refined_sites_injective`, `refined_same_profile`, `refined_optimal_law`, `network_reticulation_spectrum` | Actual graph lower bound, explicit same-profile distinct-site refinement, and actual ladder realization for every integer count at least the minimum. |

## Other displayed consequences and proof details

- `uniform_minimum_sites` and `arbitrarily_large_site_minimum` give the
  normalized one-run example and the exact `r+1` sites on `2r+2` knots.
  The graph realization/count theorems give the stated reticulation
  interpretation in the same fixed-backbone model.
- `split_atom_positive`, `split_left_sum`, `split_right_sum`, `split_mass`,
  `split_weight`, `split_sites_injective`, and `refined_card` verify the
  full refinement construction, including exact cardinality and physical
  distinctness. The graph complexity conclusion does not follow merely
  from a scalar equality.
- The family of positive runs is supplied as interval data for the exact
  minimum theorem. The Python decoder obtains it by a linear scan; the
  Lean proof checks and uses its defining properties. No Lean-certified
  JSON parser or run-extraction implementation is claimed.
- `t : Nat → Real` is strictly increasing, but only coordinates through `n`
  enter a given input. Extending a finite increasing knot list is a
  representation convention. No observations beyond the finite input
  are used (`decode_congr_on`, `stem_congr_on`).
- Indexed atom laws may be presented with redundant labels. The lower
  certificate holds even then. Distinctness is explicitly proved for
  constructed laws, and required of network source positions. A finite
  probability measure uses its distinct support as its atom index set.

## Boundary of the result

The theorem concerns fixed-edge displayed-tree average distances on a
specified metric backbone with a specified added taxon. It does not prove
backbone/topology recovery for arbitrary networks, sequence-distribution or
coalescent equivalence, noisy-input statistical guarantees, tree-child or
clock-compatible realization, or a minimum over different backbones.
The general catalogue question remains open.

## Verification and submission status

The independent exact-rational checks enumerate path-cover competitors and
literal parental switchings; they support the model interpretation and
implementation. The source auditor verifies synchronized independent
statements, implementation absence of admissions/custom axioms, and the
intended Challenge placeholder count. Neither check proves Lean elaboration.

The pinned dependencies, Challenge, Solution, comparator configuration,
metadata, theorem map, and axiom-audit source are prepared for Palomar review.
External submission and all executable proof-checking steps remain pending.
