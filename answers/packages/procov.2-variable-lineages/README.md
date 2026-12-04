# Rooted covarion likelihood with lineage-specific variable-site proportions

Question [procov.2](../../../questions/procov.2.json) asks to let the proportion of variable sites vary by lineage while retaining stochastic covarion rate switching. The extension distinguishes eligibility to vary from a site’s transient ON/OFF state. It allows lineage-specific rate generators, character-preserving membership pulses, and optional shared site flags for correlated changes. The likelihood uses small spectral blocks and preserves the stationary PROCOV model as a special case. [Wang, Susko and Roger, Discussion p. 11](https://doi.org/10.1186/1471-2148-9-225) · [Shavit Grievink et al., Implementation and Examples 1–2](https://doi.org/10.1186/1471-2148-8-317)

The package gives a runnable likelihood for a supplied rooted tree and model parameters. It also derives the expected substitution count under nonstationary hidden rates and a calibration for prescribed endpoint class proportions. The prototype is separate from the original PROCOV topology-search program. Unrestricted parameter identifiability and change-point inference remain open.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Likelihood implementation](checks/covarion.py) and [numerical replay](checks/verify.py). The replay checks 96 dense likelihoods, 225 stationary-mixture values, 90 marginal calibrations, a shared-flag example, and a 1,600-tip log-scale calculation.
- [Draft Lean](lean/VariableCovarion/Main.lean) and [Palomar descriptor](lean/palomar/VariableCovarion/formalization.yaml). Seven proof bodies, Lean compilation, and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, transitive Lake revisions, and the Python replay dependencies.

From the package directory with Python 3.14 and the [pinned numerical dependencies](checks/requirements.txt):

    python3 -m pip install -r checks/requirements.txt
    OPENBLAS_NUM_THREADS=1 python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

The source audit used PROCOV 2.0 from the author’s site. Archive SHA-256 is `d73180c3f5a3344f994cfd54ad94ca626f625f91fa02925e14e54661309c5c9f`. The reference points are `diagonalizeMatrix` and `rtop` in `mycompute_ml.c` and the full-matrix partial update in `likenode.c`. [Author release archive](https://www.mathstat.dal.ca/~hcwang/Procov/v2.0src/procov_2.0.tar.gz)

Huai-Chun Wang, Edward Susko and Andrew J. Roger posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
