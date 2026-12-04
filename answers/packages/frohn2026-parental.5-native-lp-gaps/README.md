# Integrality gaps of the parental and softwired parsimony relaxations

This package answers `frohn2026-parental.5` for Frohn's native PPS program and Fischer et al.'s native SPS program. Both ratios are unbounded on binary tree-child networks with binary characters. The binary-character SPS ratio on (n) leaves is exactly (2\lfloor n/2\rfloor) in the worst case. PPS gaps can be exponential in the number of reticulations even on level-one references.

- [Manuscript, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source audit](SOURCE_AUDIT.md)
- [Synthetic instance generators](src/instances.py), [native constraint systems](checks/native_models.py), and [exact and numerical checks](checks/verify.py)
- [Lean definitions](lean/NativeParsimonyLP/Defs.lean) and [ten draft theorem statements](lean/NativeParsimonyLP/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

For the independent numerical cross-checks, install the pinned NumPy and SciPy versions in `checks/requirements.txt`, then run `python checks/verify.py`. The script verifies rational LP witnesses against the literal rows and uses SciPy's optimizer for independent finite LP and integer comparisons. Run `python checks/sync_palomar.py` and `python checks/package_submission.py` to regenerate the Lean statement copies and archive. Ten theorem proofs are unfinished. Lean compilation and Comparator are deferred.

Martin Frohn posed the gap question, and the older softwired model is due to Mareike Fischer, Leo van Iersel, Steven Kelk and Celine Scornavacca. OpenAI Codex derived and checked the proofs and drafted Lean under vltanh’s direction.
