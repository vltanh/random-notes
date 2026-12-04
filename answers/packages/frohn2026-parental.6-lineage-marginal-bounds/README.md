# Lineage-marginal lower bounds for parental parsimony

This package answers part of `frohn2026-parental.6`. It gives a local configuration LP that dominates Frohn's original relaxation, an exact LP on moral-graph junction trees, and a reusable exact width-two branch evaluator.

- [Manuscript, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source audit](SOURCE_AUDIT.md)
- [LP and cached messages](src/lineage_bounds.py) and [independent native solver checks](checks/verify.py)
- [Lean definitions](lean/LineageMarginals/Defs.lean) and [five draft theorem statements](lean/LineageMarginals/Main.lean)
- [Standalone Palomar sources](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Use the pinned NumPy and SciPy requirements in `checks/requirements.txt`. The sample graph container in `src/instances.py` specifies a root, adjacency arcs and a character value at each leaf. Construct `Problem(graph, alphabet)`, and call `factor_bound(problem, pins)` for the local LP. Each pin is a vertex, a state and a Boolean recording inclusion. On a moral-width-two instance, `CachedJunction(problem)` provides `value`, a minimizing `labeling()`, and `pin(vertex, state, include)` for cached changes. Pass `None` to release a pin. A branch with no legal lineage assignment has value infinity. `lp_value()` independently solves the continuous width-two bag model for validation.

Run `python checks/verify.py` for the exact native program comparisons. Run `python checks/sync_palomar.py` and `python checks/package_submission.py` to regenerate the archive. Five theorem proofs are unfinished. Lean compilation and Comparator are deferred.

Martin Frohn posed the question. OpenAI Codex derived and checked the projection and caching method and drafted Lean under vltanh’s direction. The synthetic network and independent solver infrastructure reuse [PR #1955](https://github.com/vltanh/phylogenetics-open-questions/pull/1955) and [PR #1961](https://github.com/vltanh/phylogenetics-open-questions/pull/1961).
