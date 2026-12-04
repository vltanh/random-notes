# Exact local alignment updates and certificates for revised homologies

For [Morrison's alignment-update question](https://doi.org/10.1007/s00606-008-0072-5), Developing a new algorithm, p. 144, supply an old alignment, incoming sequences and the old rows eligible for revision. The method preserves the projection onto the other old rows. It jointly aligns the selected and incoming rows with affine gap costs and a soft penalty for losing or gaining old residue homologies. The [draft paper](docs/paper.pdf) proves an exact shape count and gives a single pass for conditional retain and omit scores for every variable old pair. Fixed columns containing a residue in every row allow independent windows.

The prior methods discussed in the paper include [WASABI](https://doi.org/10.1080/10635150701395340), [MAFFT extension](https://doi.org/10.1093/bioinformatics/bts578), [PAGAN](https://doi.org/10.1093/bioinformatics/bts198), [ReformAlign](https://doi.org/10.1186/1471-2105-15-265), and [exact profile merging](https://doi.org/10.1145/974614.974626). This package is a partial answer. It gives a local update and exact certificates for its objective. Choosing biologically appropriate regions and adding other evolutionary event classes remain open.

## Run the prototype

From this directory, run `python3 checks/verify.py`. The prototype uses only the Python standard library. To use it from Python, add `checks` to the module path and call `update_alignment.solve(old, new, release)`. `old` holds gapped strings, `new` holds ungapped strings, and `release` contains the zero-based indices of old rows eligible to change. Optional parameters include `gap_open`, `gap_extension`, `mismatch`, `pair_weights`, `lost`, `gained` and `allowed_prefix`. `allowed_prefix(j, counters)` defines which prefix vectors are considered. Each reported margin contains the optimal score with and without the old pair, with infinity for an infeasible outcome.

The checks compare 99 exact optimizations and 64 conditional scores with 453,421 literal alignment paths. They also check 114 exact prefix-shape counts, a strict old-homology reversal despite positive stability penalties, and a banded fixture of 24 old rows plus one incoming row and 72 scaffold columns. That fixture has 8,388 reachable states and returns 1,380 old-pair certificates.

## Lean and Palomar

[The Lean draft](lean/RevisableAlignment/Main.lean) represents occurrence-indexed alignments, weighted pair projections, the shape DAG, exact shape counts, conditional scores and the anchor reset. Eight proof bodies are unfinished. Lean compilation, Comparator execution and the dependency axiom audit are deferred. The package pins Lean `v4.37.0-rc1` and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The [standalone Palomar source archive](submission/palomar-submission.tar.gz) includes the full TeX and PDF, the pinned Lean project, Challenge, Solution, Comparator configuration and checks. Rebuild it with `python3 checks/package_submission.py` and verify with `cd submission && sha256sum -c SHA256SUMS`.

David A. Morrison posed the question. The-Anh Vu-Le directed the work, with OpenAI Codex assistance for the proof, implementation, validation and Lean draft.
