module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all FourCycleCalibration.DNA
import all FourCycleCalibration.DNADefs
import all FourCycleCalibration.Defs
import all FourCycleCalibration.FullCollision
import all FourCycleCalibration.FullCollisionDefs
import all FourCycleCalibration.Main
import all FourCycleCalibration.Model
import all FourCycleCalibration.Parity
import all FourCycleCalibration.ParityDefs
import all FourCycleCalibration.Phase
import all FourCycleCalibration.Repair
import all FourCycleCalibration.Risk
import all FourCycleCalibration.Triangle
import all FourCycleCalibration.TriangleDefs
import all FourCycleCalibration.Solution
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `PaperName/`
-- (`Basic/`, `External/` and the paper's library) and the paper's Solution in `palomar/`, but no
-- Challenge, which holds a copy of the paper's definitions under the library's names. Generate the
-- lines with
--   { find PaperName -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
-- With several papers (references/multi-paper.md), `find ProjectName` in place of `find PaperName`
-- lists every paper's modules and `Common/`, and the second `find` every paper's Solution.

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the three lists, and set `isLibraryModule`:
with one paper, every module under the root `PaperName` but the Challenge; with several, the root
`ProjectName` and each paper's Solution module.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("kernel_nonnegative", ``FourCycleCalibration.kernel_nonnegative),
   ("root_on_ab_identity", ``FourCycleCalibration.root_on_ab_identity),
   ("literal_normalization", ``FourCycleCalibration.literal_normalization),
   ("literal_correlation_formulas", ``FourCycleCalibration.literal_correlation_formulas),
   ("literal_product_formulas", ``FourCycleCalibration.literal_product_formulas),
   ("ordinary_tree_product_formula", ``FourCycleCalibration.ordinary_tree_product_formula),
   ("product_gap_identities", ``FourCycleCalibration.product_gap_identities),
   ("positive_cycle_products", ``FourCycleCalibration.positive_cycle_products),
   ("mixture_law_nonnegative", ``FourCycleCalibration.mixture_law_nonnegative),
   ("gap_comparisons", ``FourCycleCalibration.gap_comparisons),
   ("complete_cycle_region", ``FourCycleCalibration.complete_cycle_region),
   ("sorted_distance_sums", ``FourCycleCalibration.sorted_distance_sums),
   ("scale_invariant_region", ``FourCycleCalibration.scale_invariant_region),
   ("symmetric_identities", ``FourCycleCalibration.symmetric_identities),
   ("symmetric_phase", ``FourCycleCalibration.symmetric_phase),
   ("uniform_failure_family", ``FourCycleCalibration.uniform_failure_family),
   ("exact_wrong_tree_witness", ``FourCycleCalibration.exact_wrong_tree_witness),
   ("source_cycle_call", ``FourCycleCalibration.source_cycle_call),
   ("source_tree_call", ``FourCycleCalibration.source_tree_call),
   ("source_treeX_call", ``FourCycleCalibration.source_treeX_call),
   ("source_tie_call", ``FourCycleCalibration.source_tie_call),
   ("witness_algorithm_output", ``FourCycleCalibration.witness_algorithm_output),
   ("bounded_product_error", ``FourCycleCalibration.bounded_product_error),
   ("correlation_error_from_hamming", ``FourCycleCalibration.correlation_error_from_hamming),
   ("pair_product_error", ``FourCycleCalibration.pair_product_error),
   ("minimum_error", ``FourCycleCalibration.minimum_error),
   ("middle_error", ``FourCycleCalibration.middle_error),
   ("cycle_gap_error", ``FourCycleCalibration.cycle_gap_error),
   ("ordered_cycle_gap", ``FourCycleCalibration.ordered_cycle_gap),
   ("scaled_cycle_gap", ``FourCycleCalibration.scaled_cycle_gap),
   ("ordinary_tree_gap", ``FourCycleCalibration.ordinary_tree_gap),
   ("repair_certificate", ``FourCycleCalibration.repair_certificate),
   ("repair_excluded_pair", ``FourCycleCalibration.repair_excluded_pair),
   ("repair_certified_pair", ``FourCycleCalibration.repair_certified_pair),
   ("repair_tree_split", ``FourCycleCalibration.repair_tree_split),
   ("finite_six_event_bound", ``FourCycleCalibration.finite_six_event_bound),
   ("concentration_transfer", ``FourCycleCalibration.concentration_transfer),
   ("k3_character_lumping", ``FourCycleCalibration.k3_character_lumping),
   ("uniform_character_pushforward", ``FourCycleCalibration.uniform_character_pushforward),
   ("jc_as_k3", ``FourCycleCalibration.jc_as_k3),
   ("jc_character_fidelity", ``FourCycleCalibration.jc_character_fidelity),
   ("jc_kernel_composition", ``FourCycleCalibration.jc_kernel_composition),
   ("jc_kernel_mixture", ``FourCycleCalibration.jc_kernel_mixture),
   ("jc_mismatch_formula", ``FourCycleCalibration.jc_mismatch_formula),
   ("jc_corrected_distance", ``FourCycleCalibration.jc_corrected_distance),
   ("jc_distance_sum_products", ``FourCycleCalibration.jc_distance_sum_products),
   ("jc_gap_scaling", ``FourCycleCalibration.jc_gap_scaling),
   ("jc_gap_comparisons", ``FourCycleCalibration.jc_gap_comparisons),
   ("fourth_probability_identity", ``FourCycleCalibration.fourth_probability_identity),
   ("literal_fourth_formula", ``FourCycleCalibration.literal_fourth_formula),
   ("fourth_gap_identities", ``FourCycleCalibration.fourth_gap_identities),
   ("ordered_parity_gap", ``FourCycleCalibration.ordered_parity_gap),
   ("sunlet_parity_gap", ``FourCycleCalibration.sunlet_parity_gap),
   ("matched_product_score_nonpositive", ``FourCycleCalibration.matched_product_score_nonpositive),
   ("maximum_error", ``FourCycleCalibration.maximum_error),
   ("parity_score_error", ``FourCycleCalibration.parity_score_error),
   ("parity_certificate", ``FourCycleCalibration.parity_certificate),
   ("finite_index_event_bound", ``FourCycleCalibration.finite_index_event_bound),
   ("parity_concentration_transfer", ``FourCycleCalibration.parity_concentration_transfer),
   ("triangle_literal_normalization", ``FourCycleCalibration.triangle_literal_normalization),
   ("triangle_law_nonnegative", ``FourCycleCalibration.triangle_law_nonnegative),
   ("triangle_literal_correlations", ``FourCycleCalibration.triangle_literal_correlations),
   ("triangle_product_formulas", ``FourCycleCalibration.triangle_product_formulas),
   ("correlation_swap_middle", ``FourCycleCalibration.correlation_swap_middle),
   ("triangle_witness_correlations", ``FourCycleCalibration.triangle_witness_correlations),
   ("sunlet_witness_correlations", ``FourCycleCalibration.sunlet_witness_correlations),
   ("pair_summary_collision", ``FourCycleCalibration.pair_summary_collision),
   ("collision_products", ``FourCycleCalibration.collision_products),
   ("collision_parameters_positive", ``FourCycleCalibration.collision_parameters_positive),
   ("triangle_witness_law_positive", ``FourCycleCalibration.triangle_witness_law_positive),
   ("sunlet_witness_law_positive", ``FourCycleCalibration.sunlet_witness_law_positive),
   ("collision_pair_marginals", ``FourCycleCalibration.collision_pair_marginals),
   ("no_pair_summary_decoder", ``FourCycleCalibration.no_pair_summary_decoder),
   ("jc_pair_marginal_collision", ``FourCycleCalibration.jc_pair_marginal_collision),
   ("triangle_fourth_moment", ``FourCycleCalibration.triangle_fourth_moment),
   ("triangle_fourth_is_cherry_product", ``FourCycleCalibration.triangle_fourth_is_cherry_product),
   ("triangle_parity_score_nonpositive", ``FourCycleCalibration.triangle_parity_score_nonpositive),
   ("fourth_swap_middle", ``FourCycleCalibration.fourth_swap_middle),
   ("collision_fourth_moments", ``FourCycleCalibration.collision_fourth_moments),
   ("collision_site_laws_differ", ``FourCycleCalibration.collision_site_laws_differ),
   ("star_normalization", ``FourCycleCalibration.star_normalization),
   ("triangle_star_difference", ``FourCycleCalibration.triangle_star_difference),
   ("triangle_star_criterion", ``FourCycleCalibration.triangle_star_criterion),
   ("positive_star_parameter_bounds", ``FourCycleCalibration.positive_star_parameter_bounds),
   ("positive_star_triangle_equals_star", ``FourCycleCalibration.positive_star_triangle_equals_star),
   ("star_law_swap_middle", ``FourCycleCalibration.star_law_swap_middle),
   ("positive_star_swapped_parameters", ``FourCycleCalibration.positive_star_swapped_parameters),
   ("positive_star_swapped_equals_star", ``FourCycleCalibration.positive_star_swapped_equals_star),
   ("positive_star_law_collision", ``FourCycleCalibration.positive_star_law_collision),
   ("full_collision_parameters_positive", ``FourCycleCalibration.full_collision_parameters_positive),
   ("full_collision_equals_star", ``FourCycleCalibration.full_collision_equals_star),
   ("full_collision_swap_equality", ``FourCycleCalibration.full_collision_swap_equality),
   ("full_collision_normalized", ``FourCycleCalibration.full_collision_normalized),
   ("full_collision_positive", ``FourCycleCalibration.full_collision_positive),
   ("no_positive_star_full_law_decoder", ``FourCycleCalibration.no_positive_star_full_law_decoder),
   ("positive_star_alignment_likelihood", ``FourCycleCalibration.positive_star_alignment_likelihood),
   ("full_collision_alignment_likelihood", ``FourCycleCalibration.full_collision_alignment_likelihood),
   ("two_label_success_bound", ``FourCycleCalibration.two_label_success_bound),
   ("two_label_error_lower_bound", ``FourCycleCalibration.two_label_error_lower_bound)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/PaperName/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``FourCycleCalibrationChallenge.kernel_nonnegative,
   ``FourCycleCalibrationChallenge.root_on_ab_identity,
   ``FourCycleCalibrationChallenge.literal_normalization,
   ``FourCycleCalibrationChallenge.literal_correlation_formulas,
   ``FourCycleCalibrationChallenge.literal_product_formulas,
   ``FourCycleCalibrationChallenge.ordinary_tree_product_formula,
   ``FourCycleCalibrationChallenge.product_gap_identities,
   ``FourCycleCalibrationChallenge.positive_cycle_products,
   ``FourCycleCalibrationChallenge.mixture_law_nonnegative,
   ``FourCycleCalibrationChallenge.gap_comparisons,
   ``FourCycleCalibrationChallenge.complete_cycle_region,
   ``FourCycleCalibrationChallenge.sorted_distance_sums,
   ``FourCycleCalibrationChallenge.scale_invariant_region,
   ``FourCycleCalibrationChallenge.symmetric_identities,
   ``FourCycleCalibrationChallenge.symmetric_phase,
   ``FourCycleCalibrationChallenge.uniform_failure_family,
   ``FourCycleCalibrationChallenge.exact_wrong_tree_witness,
   ``FourCycleCalibrationChallenge.source_cycle_call,
   ``FourCycleCalibrationChallenge.source_tree_call,
   ``FourCycleCalibrationChallenge.source_treeX_call,
   ``FourCycleCalibrationChallenge.source_tie_call,
   ``FourCycleCalibrationChallenge.witness_algorithm_output,
   ``FourCycleCalibrationChallenge.bounded_product_error,
   ``FourCycleCalibrationChallenge.correlation_error_from_hamming,
   ``FourCycleCalibrationChallenge.pair_product_error,
   ``FourCycleCalibrationChallenge.minimum_error,
   ``FourCycleCalibrationChallenge.middle_error,
   ``FourCycleCalibrationChallenge.cycle_gap_error,
   ``FourCycleCalibrationChallenge.ordered_cycle_gap,
   ``FourCycleCalibrationChallenge.scaled_cycle_gap,
   ``FourCycleCalibrationChallenge.ordinary_tree_gap,
   ``FourCycleCalibrationChallenge.repair_certificate,
   ``FourCycleCalibrationChallenge.repair_excluded_pair,
   ``FourCycleCalibrationChallenge.repair_certified_pair,
   ``FourCycleCalibrationChallenge.repair_tree_split,
   ``FourCycleCalibrationChallenge.finite_six_event_bound,
   ``FourCycleCalibrationChallenge.concentration_transfer,
   ``FourCycleCalibrationChallenge.k3_character_lumping,
   ``FourCycleCalibrationChallenge.uniform_character_pushforward,
   ``FourCycleCalibrationChallenge.jc_as_k3,
   ``FourCycleCalibrationChallenge.jc_character_fidelity,
   ``FourCycleCalibrationChallenge.jc_kernel_composition,
   ``FourCycleCalibrationChallenge.jc_kernel_mixture,
   ``FourCycleCalibrationChallenge.jc_mismatch_formula,
   ``FourCycleCalibrationChallenge.jc_corrected_distance,
   ``FourCycleCalibrationChallenge.jc_distance_sum_products,
   ``FourCycleCalibrationChallenge.jc_gap_scaling,
   ``FourCycleCalibrationChallenge.jc_gap_comparisons,
   ``FourCycleCalibrationChallenge.fourth_probability_identity,
   ``FourCycleCalibrationChallenge.literal_fourth_formula,
   ``FourCycleCalibrationChallenge.fourth_gap_identities,
   ``FourCycleCalibrationChallenge.ordered_parity_gap,
   ``FourCycleCalibrationChallenge.sunlet_parity_gap,
   ``FourCycleCalibrationChallenge.matched_product_score_nonpositive,
   ``FourCycleCalibrationChallenge.maximum_error,
   ``FourCycleCalibrationChallenge.parity_score_error,
   ``FourCycleCalibrationChallenge.parity_certificate,
   ``FourCycleCalibrationChallenge.finite_index_event_bound,
   ``FourCycleCalibrationChallenge.parity_concentration_transfer,
   ``FourCycleCalibrationChallenge.triangle_literal_normalization,
   ``FourCycleCalibrationChallenge.triangle_law_nonnegative,
   ``FourCycleCalibrationChallenge.triangle_literal_correlations,
   ``FourCycleCalibrationChallenge.triangle_product_formulas,
   ``FourCycleCalibrationChallenge.correlation_swap_middle,
   ``FourCycleCalibrationChallenge.triangle_witness_correlations,
   ``FourCycleCalibrationChallenge.sunlet_witness_correlations,
   ``FourCycleCalibrationChallenge.pair_summary_collision,
   ``FourCycleCalibrationChallenge.collision_products,
   ``FourCycleCalibrationChallenge.collision_parameters_positive,
   ``FourCycleCalibrationChallenge.triangle_witness_law_positive,
   ``FourCycleCalibrationChallenge.sunlet_witness_law_positive,
   ``FourCycleCalibrationChallenge.collision_pair_marginals,
   ``FourCycleCalibrationChallenge.no_pair_summary_decoder,
   ``FourCycleCalibrationChallenge.jc_pair_marginal_collision,
   ``FourCycleCalibrationChallenge.triangle_fourth_moment,
   ``FourCycleCalibrationChallenge.triangle_fourth_is_cherry_product,
   ``FourCycleCalibrationChallenge.triangle_parity_score_nonpositive,
   ``FourCycleCalibrationChallenge.fourth_swap_middle,
   ``FourCycleCalibrationChallenge.collision_fourth_moments,
   ``FourCycleCalibrationChallenge.collision_site_laws_differ,
   ``FourCycleCalibrationChallenge.star_normalization,
   ``FourCycleCalibrationChallenge.triangle_star_difference,
   ``FourCycleCalibrationChallenge.triangle_star_criterion,
   ``FourCycleCalibrationChallenge.positive_star_parameter_bounds,
   ``FourCycleCalibrationChallenge.positive_star_triangle_equals_star,
   ``FourCycleCalibrationChallenge.star_law_swap_middle,
   ``FourCycleCalibrationChallenge.positive_star_swapped_parameters,
   ``FourCycleCalibrationChallenge.positive_star_swapped_equals_star,
   ``FourCycleCalibrationChallenge.positive_star_law_collision,
   ``FourCycleCalibrationChallenge.full_collision_parameters_positive,
   ``FourCycleCalibrationChallenge.full_collision_equals_star,
   ``FourCycleCalibrationChallenge.full_collision_swap_equality,
   ``FourCycleCalibrationChallenge.full_collision_normalized,
   ``FourCycleCalibrationChallenge.full_collision_positive,
   ``FourCycleCalibrationChallenge.no_positive_star_full_law_decoder,
   ``FourCycleCalibrationChallenge.positive_star_alignment_likelihood,
   ``FourCycleCalibrationChallenge.full_collision_alignment_likelihood,
   ``FourCycleCalibrationChallenge.two_label_success_bound,
   ``FourCycleCalibrationChallenge.two_label_error_lower_bound]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PaperName` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`FourCycleCalibration).isPrefixOf m && m != `FourCycleCalibration.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
