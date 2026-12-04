# How quartet agglomeration shifts the consistency threshold under DLCoal

Draft answer to `parsons2026.4`, the extension from counting every accepted quartet to counting one representative per anchor-LCA class. [Parsons et al., version 2, pp. 7 and 13](https://www.biorxiv.org/content/10.64898/2026.01.20.700722v2).

For the balanced DLCoal quartet at fixed loss and terminal widths, when the interior lengths scale as the square of the duplication rate, the leading contrast has a species-coalescence term and a pairing-dependent duplication term. The agglomerated bias coefficient is (8/675), which is (4/15) of the exclusion-only coefficient (2/45). Strict thresholds determine consistency in this regime. A certified positive-loss model lies between the two thresholds. Its true split wins under the agglomerating objective and loses under exclusion-only scoring. Equality at the leading threshold remains undecided.

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact rational finite-model certificate](checks/verify.py).
- [Lean definitions](lean/AnchorThreshold/Defs.lean), [draft targets](lean/AnchorThreshold/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
```

The check uses the standard library. The draft builds on the exact genealogy tables in [PR #1903](https://github.com/vltanh/phylogenetics-open-questions/pull/1903) and [PR #1906](https://github.com/vltanh/phylogenetics-open-questions/pull/1906), and adds the two-term limit and a finite parameter choice where the scores differ. Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Five targets have unfinished proofs. Lean and Comparator are deferred. Derivation of the statistical coupling is in the manuscript.

Rachel A. Parsons, Yunzhuo Liu, Parth Dua, Alexey Markin and Erin K. Molloy posed the question. Chao Zhang and coauthors developed ASTRAL-Pro. Matthew Rasmussen and Manolis Kellis developed DLCoal. The-Anh Vu-Le directed this research. OpenAI Codex (GPT-6.2) assisted with the phase derivation, rational certificate and Lean draft. Apache-2.0.
