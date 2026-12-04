# Failure exponents for three-taxon summaries without a substitution clock

Question [roch2012.4](../../../questions/roch2012.4.json) asks to remove the molecular clock from a comparison of species-tree estimators. With exactly observed rooted gene trees and unknown fixed species-branch mutation rates, a deterministic correction using observed gene root heights restores comparable pair scores. The corrected minimum has exact error \((2/3)e^{-Lt}\). The corrected means have an explicit rate-dependent Cramér exponent, and topology-only summaries keep their original exponent. For a long internal branch the corrected mean loses to topology voting when its internal-to-ancestral rate ratio is less than one half. [Roch, §§2–4](https://arxiv.org/abs/1207.4074)

The correction can also remove arbitrary common locus scales when some species root-to-tip lengths differ. The minimum rule is minimax on a matched three-topology family. General unknown-rate profile likelihood, independent branch-by-locus mutation rates and gene tree estimation error remain open. The input differs from stochastic Farris calibration, which can recover offsets from unrooted weighted trees or sequence data. [Dasarathy et al., §3.1](https://doi.org/10.1007/s00285-022-01731-5)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Numerical and exact replay](checks/verify.py) for 1,260 exact calibration cases and 125 moment-integral cases
- [Draft Lean](lean/NonclockTriples/Main.lean) and [Palomar descriptor](lean/palomar/NonclockTriples/formalization.yaml). Eight proof bodies, Lean compilation and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, and transitive Lake revisions.

With Python 3.11 or newer and the standard library:

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Sébastien Roch posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
