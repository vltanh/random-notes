# Submission

- [PDF](docs/paper.pdf)
- [Standalone Lean and Palomar source](WeightedOrchardMu-source.tar.gz)
- [Complete submission](submission.zip) and [SHA-256 checksum](submission.zip.sha256)

Run `python -B checks/verify.py` for executable checks and `python -B checks/build_submission.py` to rebuild the source bundles. Both assume the package directory as the working directory.

Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean compilation, Comparator, proof completion and Palomar registration are deferred. Package contributions are Apache-2.0. The cited works retain their original terms.
