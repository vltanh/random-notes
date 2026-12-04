# Guide-tree refinement from a trusted alignment core

This draft gives a partial answer to `kjer2009.10`. It starts with a guide fitted to a trusted core and admits progressively less certain blocks through guide-specific column recurrence thresholds. An admitted block keeps its base alignment and a finite set of masks derived from the alternatives. A guide change requires a strict improvement for every joint mask scenario. A sum of paired block minima computes that test exactly.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Refinement program](checks/refine.py), [example input](checks/example.json) and [verification](checks/verify.py)
- [Draft Lean statements](lean/palomar/GuideRefinement/Solution.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz)

## Replay

Use Python 3.10 or later. The scripts use only the standard library.

```sh
python3 checks/refine.py checks/example.json
python3 checks/verify.py
```

The example starts with the quartet guide `AB`, admits the medium block at threshold `1/2`, and changes to `AC` with a certified gain of one parsimony step. The harder block qualifies under `AC`. The test suite also includes a case where the untrimmed base favors a switch but one mask reverses the gain.

## Input and output

The program consumes one JSON object with:

- `taxa`, a list of distinct taxon names.
- `trees`, a mapping from guide IDs to nested binary pairs of taxon names. Each tree includes every taxon exactly once.
- `core`, a mapping from taxon names to the aligned rows of the trusted core.
- `blocks`, a mapping from disjoint block IDs to their guide-specific versions. Each block has one entry per guide, with `base` and a nonempty `alternatives` list. All versions and alternatives of a block must give the same ungapped sequence for each taxon.
- `thresholds`, a nonincreasing list of numbers or fraction strings in `(0, 1]`.

Use ASCII residue letters and `-` for gaps. The program reports the initial and final guide, admission and update history, frozen guide and column confidence for each admitted block, unadmitted blocks, and final worst-case margins against challengers. A positive margin is an improvement measured in parsimony steps. Repeated alternatives affect recurrence frequencies while equivalent masks are deduplicated for scoring.

The guide set and the alignment ensembles are inputs. The certificate covers the supplied mask model, and the example checks algorithmic behavior on synthetic data.

## Formalization

The Lean toolchain is pinned to `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Six declarations cover threshold relaxation, the sharp minimum, the strict improvement criterion, composition and the move count. Four solution proofs are unfinished. Lean compilation and Comparator execution were deferred.

```sh
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

Karl M. Kjer, Usman Roshan and Joseph J. Gillespie proposed the staged refinement. The-Anh Vu-Le directed the work, with OpenAI Codex assistance. The manuscript credits the published work on guide iteration, column recurrence and Fitch scoring.
