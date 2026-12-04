# Inconsistency of exclusion-only quartet scoring under DLCoal

Draft answer to `parsons2026.2`, the question whether the exclusion-only objective recovers the species topology under DLCoal with correct rooted duplication tags. [Parsons et al., version 2, pp. 14 and 22](https://doi.org/10.64898/2026.01.20.700722).

The answer is negative under the source model's branch-specific population widths. For a resolved ultrametric tree with true split AB|CD, positive duplication and loss rates, and heterogeneous terminal widths, the expected count for AC|BD exceeds that of AB|CD by more than `lambda^2 / 10000`. Exact six-lineage counting gives the mechanism. The two species with surviving duplicate lineages favor their own pairing after exclusion. The paper bounds contributions from every other history, so the strong law gives inconsistency for any fixed member of the counterexample family. The result concerns the exclusion-only objective. Equal-width models and the full agglomerating objective are separate questions.

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact enumerators and rational bound check](checks/verify.py).
- [Lean definitions](lean/ExclusionQuartets/Defs.lean), [draft targets](lean/ExclusionQuartets/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
```

The check uses the Python standard library. Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Five statements have unfinished proofs. Lean and Comparator runs are deferred. The Lean contrast theorem takes explicit coupling inequalities as hypotheses. Their derivation from the generative model is in the manuscript.

Rachel A. Parsons, Yunzhuo Liu, Parth Dua, Alexey Markin and Erin K. Molloy posed the question. Matthew Rasmussen and Manolis Kellis developed DLCoal. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the proof, exact checks and Lean draft. Apache-2.0.
