# Submission

- [Rendered paper](docs/paper.pdf)
- [Standalone Palomar and Lean sources](OrchardMu-source.tar.gz)
- [Complete submission](submission.zip) and [SHA-256](submission.zip.sha256)

Run `python -B checks/verify.py` from this package directory for the exact checker and `python -B checks/build_submission.py` to rebuild the archives. The builder compares the theorem interfaces and verifies the manifest.

Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean compilation, Comparator, proof completion and Palomar registration are deferred. Four proofs remain unfinished. Package contributions use Apache-2.0. The cited publications retain their own terms.
