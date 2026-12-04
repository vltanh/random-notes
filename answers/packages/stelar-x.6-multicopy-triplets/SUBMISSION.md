# Submission

- [Rendered paper](docs/paper.pdf)
- [Standalone Lean and Palomar source](StelarMulticopy-source.tar.gz)
- [Full package](submission.zip) and [SHA-256](submission.zip.sha256)

Run `python -B checks/verify.py` for exact synthetic tests and `python -B checks/build_submission.py` to rebuild and verify the archives. Run both from the package directory.

The source pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean compilation, Comparator, proof completion and Palomar registration are deferred. Four proofs are unfinished. Package contributions use Apache-2.0. The cited works retain their own terms.
