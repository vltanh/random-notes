# Multiple-allele error exponents for three species

Question [roch2012.3](../../../questions/roch2012.3.json) asks for the multi-allele extension of Roch’s error-exponent comparison. With exact clocklike genealogies, any fixed equal positive number of alleles per species, and the constant-size coalescent, GLASS and profiled Maximum Tree have the exact exponent (-log p), where (p) is the one-locus probability of no early sister-species merger. For candidates with matched known divergence times, a likelihood using the observed within-species count paths has a strictly greater exponent whenever at least two alleles are sampled per species. [Roch, §4 p. 303](https://arxiv.org/abs/1207.4074) · [Takahata, equation (14)](https://doi.org/10.1093/genetics/122.4.957) · [Liu, Yu and Pearl, §2](https://doi.org/10.1007/s00285-009-0260-0)

Finite coalescent recursions also give error exponents for collapsed-topology voting, SC and STEAC. All formulas reduce to Roch’s when there is one allele per species. The strict likelihood comparison requires known times. The direct full-multi-allele STAR and MDC variants remain open here. [Rosenberg, §§2.1 and 3.2](https://doi.org/10.1006/tpbi.2001.1568) · [Helmkamp, Jewett and Rosenberg, §§2–3](https://doi.org/10.1089/cmb.2012.0042)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Computational replay](checks/verify.py) with 240 clock reductions, 60 multiple-allele count and likelihood cases, 18 moment checks, and comparisons with two entries of Takahata’s Table 2
- [Draft Lean](lean/MultialleleTriples/Main.lean) and [Palomar descriptor](lean/palomar/MultialleleTriples/formalization.yaml). Ten proof bodies, Lean compilation, and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, and transitive Lake revisions.

With Python 3.11 or newer:

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Sébastien Roch posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
