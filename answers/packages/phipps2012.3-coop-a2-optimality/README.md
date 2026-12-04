# Algorithm A2 can realize a circular split metric with excess faces

Question [phipps2012.3](../../../questions/phipps2012.3.json) asks whether Algorithm A2 always gives a minimum-face COOP realization. For the input in this draft, a permitted clockwise greedy scan finds an allowed minimum partition. Its A2 output realizes the original metric on nine taxa and keeps four faces after pruning. A cycle with two noncrossing chords realizes the same metric with three faces. Joining \(t\) copies at one taxon gives four faces per copy in the A2 run and three per copy in the comparison graph. [Phipps and Bereg, §6](https://doi.org/10.1109/TCBB.2011.109)

The published procedure leaves the greedy starting point open. The draft exhibits the starting point, checks the exact induced tree metric, and gives an edge-deletion certificate. The authors' archived software page identifies a release whose executable remains unavailable for a native tie-breaking comparison. [Archived PhippsNetwork project page](https://web.archive.org/web/20190724091910/http://www.utdallas.edu/~sxb027100/PhippsNetwork/)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact Python replay](checks/verify.py), including 2,324 smaller partition exclusions, 36 terminal distances, 16 edge-deletion checks, and seven vertex sums.
- [Lean draft](lean/CoopFaceExcess/Main.lean) and [Palomar descriptor](lean/palomar/CoopFaceExcess/formalization.yaml). Six theorem proofs, Lean compilation, and Comparator execution are deferred.
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1 and Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 with the transitive Lake manifest.

With Python 3.11 or newer:

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed this work with OpenAI Codex assistance in research, checking, and drafting.
