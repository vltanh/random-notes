# Batched likelihood gradients for covarion mixtures with lineage-specific switching

Question [procov.3](../../../questions/procov.3.json) asks for a covarion model with switching rates that vary across both sites and lineages. This package gives a finite site-class mixture with branch-specific hidden generators and a gradient for all free switch rates, substitution multipliers, branch times, and mixture logits. It accumulates the site-pattern contributions before applying one small matrix Fréchet adjoint per edge, category and symbol mode. [PROCOV, Discussion p. 11](https://doi.org/10.1186/1471-2148-9-225) · [Zhou et al., Models](https://doi.org/10.1093/molbev/msp248) · [Ji et al., Eqs. 3–5](https://doi.org/10.1093/molbev/msaa130)

The replay checks 366 directional derivatives against an independent dense construction and fits lineage and category switch contrasts in a fixed-tree synthetic example. The runnable prototype covers a fixed rooted tree. Native PROCOV topology-search integration, selection of the number of site classes, and general identifiability remain open.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Likelihood and gradient implementation](checks/gradient.py) and [replay](checks/verify.py). The public score includes an `EdgeGradient.switch_rate` method for a free off-diagonal row-generator rate.
- [Draft Lean](lean/CovarionGradients/Main.lean) and [Palomar descriptor](lean/palomar/CovarionGradients/formalization.yaml). Seven proof bodies, Lean compilation and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, the transitive Lake revisions, and the Python numerical dependencies.

From the package directory with Python 3.14:

    python3 -m pip install -r checks/requirements.txt
    OPENBLAS_NUM_THREADS=1 python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Huai-Chun Wang, Edward Susko and Andrew J. Roger posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
