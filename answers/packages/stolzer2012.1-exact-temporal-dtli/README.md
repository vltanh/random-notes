# Exact temporal optimization in the Stolzer DTLI model

Question [stolzer2012.1](../../../questions/stolzer2012.1.json) asks how to find an optimal temporally feasible reconciliation when all unrestricted optimal histories fail the timing test. For each ordering of the active internal species nodes, a dynamic program retains just the largest parent rank from earlier transfers along the gene ancestry path. Taking the minimum over these orders gives the exact feasible optimum of the original additive DTLI chart. [Stolzer et al., Algorithm 2.1.1 and §2.2](https://doi.org/10.1093/bioinformatics/bts386)

The synthetic binary and polytomy fixtures raise the minimum parsimony score from 17 to 20 and from 16 to 19 after timing is enforced. The original Notung 2.9.1.5 executable generates two and one unrestricted optima for these inputs, then raises an array-index error during its temporal consistency check. Both implementations report two transfers and cost six on a feasible control. [Official Notung release](https://amberjack.compbio.cs.cmu.edu/Notung/download.html)

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact Python checks](checks/verify.py) for two impossible unconstrained optima sets, a feasible control, 120 independent ranked versus direct searches and 6,638 traced histories
- [Draft Lean](lean/TemporalDTLI/Main.lean) and [Palomar descriptor](lean/palomar/TemporalDTLI/formalization.yaml). Six proof bodies, Lean compilation and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, and transitive Lake revisions.

Run from the package with Python 3.11 or newer.

    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

To include the optional native comparison, pass `--notung-jar PATH` to the checker and `--java PATH` if Java is outside the default path. The checker pins the JAR's SHA-256. The binary is available from the official release and is not bundled.

Stolzer, Lai, Xu, Sathaye, Vernot and Durand posed the question. The-Anh Vu-Le directed the contribution with OpenAI Codex assistance in research, checking, and drafting.
