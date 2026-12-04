# BROOQS spectral ordering for small cycles

This package records a partial answer to brooqs.1. It proves recovery for all positive four-component cycles and all positive reflection-symmetric five-component cycles, including asymmetric open neighborhoods around the latter. It gives a finite-gene error bound in terms of the centered eigenvalue gap and the smallest consecutive oriented area.

Exact rational certificates cover a correct nineteen-component order and a twenty-component failure just outside the conjectured range. A separate five-component example reproduces a reversal in the pinned binary64 implementation while its exact population order is correct. General nonsymmetric cycles of sizes five through nineteen remain open.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-results audit](SOURCE_AUDIT.md)
- [Rational checker](checks/verify.py) and [certificate data](checks/certificates.json)
- [Draft Lean results](lean/CycleSpectral/Main.lean) and [Palomar targets](lean/palomar/CycleSpectral/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run the certificates with Python 3.11 or later and the standard library.

    python checks/verify.py

Optional certificate generation uses mpmath 1.3.0. The native numerical demonstration uses NumPy 2.4.4 and the official BROOQS file at the pinned revision described in the audit. The replay script checks its SHA-256 before invoking the routine.

    python checks/generate_certificates.py
    python checks/replay_native.py /path/to/circular_seriation.py

All eight Lean targets have unfinished proofs. The Lean draft models the component CF law after the reduction to two parental trees. The concentration statement assumes independent bounded matrix observations with the same entry means. Numerical replay and the rational inertia algorithm remain outside the Lean scope. Lean compilation, Comparator, and independent mathematical review are deferred.

Shayesteh Arasti and Siavash Mirarab posed the question. OpenAI Codex derived the arguments, wrote the rational checks and drafted the Lean statements under vltanh's direction.
