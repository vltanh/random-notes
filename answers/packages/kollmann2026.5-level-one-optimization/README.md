# Computing minimum cherry-picking covers on short-cycle networks

This package answers part of `kollmann2026.5`. It gives exact polynomial-time minimum ordinary orchard cover values on a short-block class and determines the tree-child covering number on every rooted binary level-one network.

- [Manuscript, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source audit](SOURCE_AUDIT.md)
- [Exact Python computation](src/cover.py) and [independent exhaustive graph check](checks/verify.py)
- [Lean definitions](lean/BlockCover/Defs.lean) and [draft statements](lean/BlockCover/Main.lean)
- [Standalone Palomar sources](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The reference implementation accepts a binary level-one graph in `network.Network` form. With `src` on `PYTHONPATH`, `covering_number(N)` computes the exact orchard value on the paper's admissible class. It raises `ValueError` outside that class. `covering_number(N, tree_child=True)` computes the constrained value or returns `None` when infinite. `tree_child_obstruction(decompose(N))` returns an uncovered pair or rooted triple in the infinite case. For a finite instance, `sequence(plan(decompose(N)), i)` generates an indexed optimal cover row with no need to enumerate other rows.

Run `python checks/verify.py` from this package with Python 3.10 or later. The graph checker enumerates all minimal reductions and verifies exact minimum covers and the generated sequences. It uses the standard library. Run `python checks/sync_palomar.py` and `python checks/package_submission.py` to recreate the archived sources; omit temporary TeX logs before regenerating the archive. Seven Lean statements are unfinished. Lean compilation and Comparator are deferred. The toolchain and transitive dependencies are pinned in `lean/`.

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question. OpenAI Codex derived the recurrence and tree-child classification, prepared the implementation, checked the finite examples, and drafted the Lean statements under vltanh’s direction. The graph parser and independent simulation reuse the companion [finite-cover draft](https://github.com/vltanh/phylogenetics-open-questions/pull/1934) at commit `79e0d904e8d3c75c2b15550701d3e0052cd5031b`.
