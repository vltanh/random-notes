# Cherry-picking covers of reticulation-bearing subnetworks

This package answers `kollmann2026.2` for rooted binary level-one references with all binary displayed subnetworks as targets. Targets can retain reticulations. The manuscript classifies finite orchard covers and finite tree-child covers on this class and computes exact minimum values for forks and triangles with an optional root diamond.

- [Manuscript, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source audit](SOURCE_AUDIT.md)
- [Construction, certificates and exact value routines](src/network_targets.py) and [exhaustive checker](checks/verify.py)
- [Lean definitions](lean/ReticulateTargets/Defs.lean) and [draft theorem statements](lean/ReticulateTargets/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Use Python 3.10 or later with `src` on `PYTHONPATH`. The graph input is the `network.Network` class. `orchard_obstruction` and `tree_child_obstruction` return an uncovered two-leaf subnetwork when their corresponding cover is infinite. On passing orchard inputs, `common_covering_sequence` constructs a common-survivor sequence for a specified target. Within the value theorem's domain, `optimal_size` returns the exact ordinary cover size and `optimal_portfolio` streams an optimal cover.

Run `python checks/verify.py` to enumerate small subnetworks and reductions and verify the grid recurrence. Run `python checks/sync_palomar.py` and `python checks/package_submission.py` to regenerate the archive. Nine Lean proof obligations remain unfinished. Lean compilation and Comparator are deferred. The toolchain and transitive dependencies are pinned.

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question. OpenAI Codex derived the reticulate-target results, prepared executable checks and drafted Lean under vltanh’s direction. The graph routines and mathematical definitions share infrastructure with [PR #1941](https://github.com/vltanh/phylogenetics-open-questions/pull/1941) at commit `af8b4811de7d20f4d97dac79c458def9c939ba43`.
