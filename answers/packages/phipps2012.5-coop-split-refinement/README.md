# A geodesic obstruction to split refinement of Algorithm A2

Question [phipps2012.5](../../../questions/phipps2012.5.json) asks whether the weighted core produced by Algorithm A2 can always be transformed into a split network by subdividing each edge according to its contributing labels. A permitted seven-taxon run realizes its original metric for all positive split weights. Its distances from a partition vertex to one original taxon nevertheless force a label repetition on every shortest subdivided path. This refutes universal refinement under the standard all-vertex geodesic condition used by Huson and Bryant. [Phipps and Bereg, §§1, 5 and 6](https://doi.org/10.1109/TCBB.2011.109) · [Huson and Bryant, (N2)](https://doi.org/10.1093/molbev/msj030)

The witness meets the weaker printed cut condition for all 16 label orders. One order gives an exact planar parallel-edge drawing with rational unit vectors. The paper gives a finite test for fixed oriented vectors and a 2-SAT reduction when each edge has at most two contributing labels, for crossings with shared incidences. Universal weak geometric refinement remains open. The legacy executable's tie-breaking remains untested. [Archived PhippsNetwork page](https://web.archive.org/web/20190724091910/http://www.utdallas.edu/~sxb027100/PhippsNetwork/)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Python replay](checks/verify.py) for 78 infeasible smaller partitions, 67 positive weight vectors, all 16 subdivisions, and the exact rational drawing
- [Draft Lean](lean/CoopSplitRefinement/Main.lean) and [Palomar descriptor](lean/palomar/CoopSplitRefinement/formalization.yaml). Seven Lean proof bodies, Lean compilation and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1 and Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 with transitive dependencies in the Lake manifest.

With Python 3.11 or newer and its standard library:

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
