# The complexity of cherry-picking covers for an explicit family of subtrees

This package answers `kollmann2026.6` for binary reference trees with an explicitly listed family of induced-subtree targets. Minimum cover equals target-conflict chromatic number. One or two sequences can be tested and generated in polynomial time. Each fixed budget of at least three is NP-complete, including budget three with at most five labels per target.

- [Manuscript, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source audit](SOURCE_AUDIT.md)
- [Orientation and conflict routines](src/color_cover.py) and [recursive exact checker](checks/verify.py)
- [Lean definitions](lean/ExplicitCover/Defs.lean) and [seven draft theorem statements](lean/ExplicitCover/Main.lean)
- [Standalone Palomar sources](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The Python source uses nested pairs to represent the rooted binary reference tree. A target is a nonempty label subset. `BinaryTree.requirements` supplies the forced orientations, `two_colors` returns a proper two-coloring or `None`, and `portfolio` constructs full optimal sequences given an optimal coloring. The two graph embeddings are available from `graph_instance`.

Run `python checks/verify.py` from the package with Python 3.10 or later. It compares the orientation rules with direct recursive simulation, and checks both embeddings and their reconstructed covers against direct graph coloring. Run `python checks/sync_palomar.py` and `python checks/package_submission.py` to recreate the archived sources. All seven Lean proofs are unfinished. Lean compilation and Comparator are deferred. The Lean toolchain and transitive dependencies are pinned in `lean/`.

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question. OpenAI Codex derived the equivalence and the reductions, prepared and ran executable checks, and drafted Lean under vltanh’s direction.
