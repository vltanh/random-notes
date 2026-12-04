# A finite-sequence threshold for GLASS and its comparison with likelihood

Question [roch2012.2](../../../questions/roch2012.2.json) asks how GLASS/Maximum Tree and genuine species likelihood differ when the input is a finite sequence alignment. For three species under a clocklike Jukes–Cantor model, this package derives the GLASS locus-length threshold ((log L-loglog L)/I_b+O(1)), where (L) is the number of loci and (I_b) is the negative log single-site match probability at the species root. The Poisson window gives explicit error probabilities for both uniform and unresolved ties. The results also apply when GLASS receives trees estimated by three-taxon clock UPGMA. Prior work demonstrated the fixed-length collapse mechanism. [Roch, §4 p. 303](https://arxiv.org/abs/1207.4074) · [DeGiorgio and Rosenberg, §5.2 and Fig. 4A](https://doi.org/10.1016/j.tpb.2016.02.002)

Integrated species likelihood is exponentially consistent even with one site per locus. At matched known divergence times and rates, its exact exponent is a finite computable Hellinger exponent that approaches the exact-gene exponent as locus length grows. A separate exponential bound covers profiling the nuisance parameters at any fixed locus length. The exact profiled exponent and extensions to other gene tree estimators remain open.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Replay](checks/verify.py) with 60 independent exact JC site-pattern probabilities, 15 integrated histogram families, and 36 Poisson-window calibrations
- [Draft Lean](lean/FiniteSiteTriples/Main.lean) and [Palomar descriptor](lean/palomar/FiniteSiteTriples/formalization.yaml). Twelve proof bodies, Lean compilation, and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, and transitive Lake revisions.

With Python 3.11 or newer:

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Sébastien Roch posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
