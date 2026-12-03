# Split-guided sparse quartet queries for SVDquest

This draft addresses [`svdquest.10`](../../../questions/svdquest.10.json). For a search space defined by (m) allowed nontrivial splits on (n) taxa containing the target's splits, at most (m-n+3) adaptive quartet queries recover the target with exact answers. All queries can share a fixed reference taxon. This query budget is attained by a family of constraints. The paper also gives a nonadaptive construction, a deterministic corruption bound and a finite-alignment SVDquartets guarantee.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Executable finite checks](checks/verify.py)
- [Lean statement inventory](docs/REPORT.md)
- [Prior-work review and credits](docs/PRIOR_WORK.md)
- [Pinned standalone Palomar source archive](submission.zip)

Run `python3 checks/verify.py` to check constrained finite examples, corrupted labels and the pendant-triple construction. Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Six library proofs remain unfinished. Lean and Comparator compilation were deferred.
