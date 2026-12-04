# Error exponents of three-species summaries with estimated gene trees

Question [roch2012.1](../../../questions/roch2012.1.json) asks for Roch’s large-deviation comparison when gene trees and their ages are estimated. This package gives exact fixed-length exponents for three-taxon clock UPGMA followed by (R^*), STAR, MDC, STEAC, or SC under Jukes–Cantor. It covers both completed and abstaining votes. For every joint increase in locus length and count, the summary exponents converge to Roch’s exact-gene values. The proof controls the moments of clipped inverse-JC errors through the UPGMA projection. [Roch, Claims 3.2–3.3 and §4](https://arxiv.org/abs/1207.4074) · [Zhu and Yang, Two-Step Method](https://doi.org/10.1093/molbev/msab009)

A calibrated vote that retains estimated ages and the number of tied minimum scores attains the best exponent for those compressed data. At one site per locus it ties the full matched likelihood, as do abstaining votes and the estimated coalescence mean. Randomly assigning uninformative loci a topology strictly lowers the exponent. The related GLASS and integrated ML analysis appears in a separate package. Other tree estimators and the exact profiled likelihood exponent remain open here. [Companion PR #1933](https://github.com/vltanh/phylogenetics-open-questions/pull/1933)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Computational replay](checks/verify.py) with 18 exact histogram cases, numerical exponent comparisons and 8,100 exact UPGMA perturbation checks
- [Draft Lean](lean/NoisySummaryTriples/Main.lean) and [Palomar descriptor](lean/palomar/NoisySummaryTriples/formalization.yaml). Eight proof bodies, Lean compilation, and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, and transitive Lake revisions.

With Python 3.11 or newer:

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Sébastien Roch posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
