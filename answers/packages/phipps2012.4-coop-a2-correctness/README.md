# A four-split obstruction to metric realization by Algorithm A2

Question [phipps2012.4](../../../questions/phipps2012.4.json) asks for a proof of metric realization by Algorithm A2 in Phipps and Bereg, §4 footnote 2 and §6.

For the six-taxon order and split endpoints in the draft paper, a permissible minimum partition leads A2 to return distance 4 for an original pair at split distance 2. For arbitrary positive weights the excess is twice the least weight on splits \(a,b,d\). A cyclic greedy pass permitted by §4.3 attains the failing partition. Another legal minimum partition succeeds on the same input. The archived software page identifies the release archive, which was unavailable, so its tie-breaking remains untested. [Original paper](https://doi.org/10.1109/TCBB.2011.109) · [Archived software page](https://web.archive.org/web/20190724091910/http://www.utdallas.edu/~sxb027100/PhippsNetwork/)

The paper also gives the exact metric for any fixed inscription and proves that the published clique condition suffices when partition arcs keep all endpoints in every original gap together and the inner graph realizes the required restricted metric. The proof treats one inscription step. A recursive implementation needs a separate progress rule and metric-preserving pruning.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact Python checker](checks/verify.py) for the witness, a successful alternative, 257 positive weight vectors, and 47,835 terminal-pair comparisons across 3,189 minimum partitions of 206 small systems. All 1,188 minimum partitions that preserve gaps passed.
- [Lean statements](lean/CoopInscription/Main.lean) and [Palomar descriptor](lean/palomar/CoopInscription/formalization.yaml). Five proof bodies, Lean compilation, and Comparator execution are pending.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1 and Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 with transitive revisions in the Lake manifest.

Run the checker and rebuild the archive from this directory with Python 3.11 or newer using only the standard library.

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed the contribution with OpenAI Codex assistance in research, checking, and drafting.
