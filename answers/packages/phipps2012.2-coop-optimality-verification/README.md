# Verifying minimum-face realizations with small plane cores

Question [phipps2012.2](../../../questions/phipps2012.2.json) asks how to verify that a specific realization minimizes the number of bounded faces. For rational circular split metrics, exact verification uses enumeration of reduced plane cores and a polynomial fixed-embedding test. With a cap \(F\), \(h\) positive singleton split weights, \(n\) taxa and input bit length \(L\), the running time is \((n+F+h)^{O(F+h)}\operatorname{poly}(L)\). Taxa assigned to both appearances of a bridge are ordered by distance from an outside terminal. [Original question, §6](https://doi.org/10.1109/TCBB.2011.109) · [Fixed-embedding Theorems 1 and 23](https://arxiv.org/abs/2607.02883v2)

The nine-taxon example has a three-face optimum. An exact repelling-path calculation excludes 298 lower-face placements, and the replay verifies 144 realizable controls. For a supplied graph, nonoptimality has a polynomial-size rational certificate, putting optimality verification in coNP. Unrestricted polynomial solvability and coNP-hardness remain open. [Nine-taxon A2 example](https://github.com/vltanh/phylogenetics-open-questions/pull/1908)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact Python low-face verifier](checks/verify.py)
- [Lean statements](lean/CoopVerify/Main.lean) and [Palomar descriptor](lean/palomar/CoopVerify/formalization.yaml). Six proofs, Lean compilation, and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1 and Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, including transitive Lake dependencies.

With Python 3.11 or newer and its standard library:

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
