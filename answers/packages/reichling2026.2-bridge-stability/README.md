# Bridge and reticulation annotations lost by leaf-path counts

Draft answer to `reichling2026.2`. The source asks whether the ordinary μ-representation determines bridges and reticulation stability for nonbinary strongly reticulation-visible networks. [Reichling, van Iersel and Murakami, §5, p. 33](https://doi.org/10.1016/j.aam.2025.102953).

The answer is negative. Two stack-free strongly reticulation-visible networks on three leaves have equal profiles at every named vertex. The profile `(2,2,0)` labels a bridge node and a stable reticulation in only one. Both annotations are determined on one or two leaves, so three is the sharp leaf threshold. Independent copies yield exponentially many distinct annotations, including pairs that have the same degree histogram. When the reticulation profiles are supplied, a polynomial calculation recovers the bridges, stable leaves, and indegrees. This also gives ordinary μ recovery for reticulation-visible networks without tree-clones.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact fixture, product, and small-network checks](checks/verify.py).
- [Lean definitions](lean/MuBridge/Defs.lean), [theorem targets](lean/MuBridge/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
```

The verifier uses Python's standard library. Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All six theorem targets have unfinished proofs. Lean and Comparator checks are deferred.

Christopher Reichling, Leo van Iersel and Yukihiro Murakami posed the question. The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6.2) assisted with the construction, proofs, exact checks and Lean draft. Apache-2.0.
