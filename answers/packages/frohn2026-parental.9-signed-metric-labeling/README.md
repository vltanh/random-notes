# Parental parsimony as signed metric labeling at reticulation depth one

This package answers part of `frohn2026-parental.9`. It reduces the native Hamming PPS on binary tree-child networks of reticulation depth at most one to exact pairwise labeling. For a binary character, it characterizes when the resulting objective admits a nonnegative metric-labeling representation after independent flips and gives exact cut algorithms.

- [Manuscript, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source audit](SOURCE_AUDIT.md)
- [Pairwise reduction and exact optimizer](src/signed_labeling.py) and [native integer-program cross-check](checks/verify.py)
- [Lean definitions](lean/SignedParsimony/Defs.lean) and [seven draft theorem statements](lean/SignedParsimony/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The reference graph is a binary tree-child network with reticulation depth at most one. The graph container and synthetic examples are in `src/instances.py`. Call `decompose(graph)` first. `pair_tables` takes a finite Hamming alphabet, while `binary_energy` prepares a signed graph for the binary case. `solve_binary` reports twice the integer PPS cost and a minimizing root-component label assignment. It uses one minimum cut if the graph is balanced, or branches on a supplied balance deletion set, with all negative edges as the default deletion set. `binary_lineages` recovers the full set-valued assignment. The theoretical reduction to edge bipartization supplies fixed-parameter preprocessing for obtaining a smaller deletion set.

Install the pinned NumPy and SciPy packages from `checks/requirements.txt` and run `python checks/verify.py`. The tests compare pair tables, signed objectives, cut solutions and reconstructed assignments with the native integer program. Run `python checks/sync_palomar.py` and `python checks/package_submission.py` to regenerate the standalone archive. Seven theorem proofs are unfinished. Lean compilation and Comparator are deferred.

Martin Frohn posed the question. OpenAI Codex derived the reduction and criterion, implemented and checked the algorithms, and drafted Lean under vltanh’s direction. The native-program checker and synthetic network infrastructure reuse [PR #1955](https://github.com/vltanh/phylogenetics-open-questions/pull/1955) at commit `2b66c048e0404893007417e613655eb39e966889`.
