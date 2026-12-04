# Inconsistency of the ASTRAL-Pro per-locus objective under DLCoal

Draft answer to `parsons2026.1`, Conjecture 1 about the ordinary ASTRAL-Pro optimum with true rooting and duplication tags. [Parsons et al., version 2, pp. 9–10](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2).

The result is negative under the source model's branch-specific population widths. On a resolved ultrametric AB|CD tree with positive duplication and loss rates, the ordinary per-locus objective gives AC|BD a strictly larger expected score. The proof uses the original equivalence rule, which counts each four-species set and anchor LCA once. The pinned ASTER scoring routines confirm the exact class counts in 10,998 synthetic rooted histories. The theorem assumes supplied correct roots and tags. It leaves equal-width models and rerooting heuristics separate. [Zhang et al., Definitions 2–6](https://doi.org/10.1093/molbev/msaa139).

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact verifier](checks/verify.py) and [test-only native score harness](checks/native_score.cpp).
- [Lean definitions](lean/LocusQuartets/Defs.lean), [draft statements](lean/LocusQuartets/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
```

The main verification uses the Python standard library. The optional native replay uses C++17 and the pinned ASTER headers as described in the source audit. Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Six theorem targets have unfinished proofs. Lean and Comparator runs are deferred. The Lean contrast theorem assumes explicit coupling inequalities proved from DLCoal in the manuscript.

Rachel A. Parsons, Yunzhuo Liu, Parth Dua, Alexey Markin and Erin K. Molloy posed the question. Chao Zhang and coauthors developed ASTRAL-Pro. Matthew Rasmussen and Manolis Kellis developed DLCoal. The-Anh Vu-Le directed this work. OpenAI Codex (GPT-6.2) assisted with the proof, score checks, native harness and Lean draft. Apache-2.0.
