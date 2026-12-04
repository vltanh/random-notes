# When maternal-only DLCoal histories are rare

Draft answer to `parsons2026.3`, the question of parameter settings suppressing the terminal-duplication histories behind the quartet exchangeability obstruction. [Parsons et al., version 2, pp. 14–15](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2).

There are explicit regimes. With loss rate above duplication rate, the probability of two or more multicopy terminals in the pruned count envelope is at most (6(lambda/mu)^2) conditional on all four species being present. For raw maternal-only histories, increasing the terminal pair coalescence rates suppresses retention of separate ancestral lineages. We give positive-loss formulas for the strict no-merger event, bounds for partial mergers, and a separate expected quartet-choice mass. Rarity of these histories by itself does not guarantee consistency. [Related objective counterexamples](https://github.com/vltanh/phylogenetics-open-questions/pull/1903), [agglomerating objective](https://github.com/vltanh/phylogenetics-open-questions/pull/1906).

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Certified evaluator](checks/history_bounds.py), [synthetic parameters](checks/example.json), and [closed-form checks](checks/verify.py).
- [Lean definitions](lean/MaternalHistory/Defs.lean), [draft statements](lean/MaternalHistory/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 checks/history_bounds.py checks/example.json
```

Inputs supply the common duplication and loss rates, four terminal lengths and pair rates in A, B, C, D order, and the two corresponding internal lengths and pair rates. Rationals can be provided as strings. Increase `cutoff` to tighten the weighted Poisson tail, and `subdivisions` to tighten the integral bounds. The evaluator uses the Python standard library and prints outward-rounded intervals.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Six targets have unfinished proofs. Lean and Comparator checks are deferred. The stochastic interpretation and the Riemann interval construction are in the manuscript and checks.

Rachel A. Parsons, Yunzhuo Liu, Parth Dua, Alexey Markin and Erin K. Molloy posed the question. Matthew Rasmussen and Manolis Kellis developed DLCoal. The-Anh Vu-Le directed this research. OpenAI Codex (GPT-6.2) assisted with the probability calculations, interval implementation, checks and Lean draft. Apache-2.0.
