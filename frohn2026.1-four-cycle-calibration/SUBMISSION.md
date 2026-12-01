# Palomar verification handoff

Prepared for verification/submission; **not submitted or accepted**. Overall catalogue result: **Partial**. The local population classification, calibrated certificates, pairwise obstruction and full-CFN-law ambiguity family are **Claimed** mathematical results with source-reviewed uncompiled Lean drafts.

- Lean project: `frohn2026.1-four-cycle-calibration/lean`
- Challenge: `palomar/FourCycleCalibration/Challenge.lean`
- Solution: `palomar/FourCycleCalibration/Solution.lean`
- Comparator: `palomar/FourCycleCalibration/comparator.json`
- Metadata: `palomar/FourCycleCalibration/formalization.yaml`
- Targets: all **99 public theorem declarations**.
- Lean: `leanprover/lean4:v4.37.0-rc1`
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`

Challenge imports only `FullCollisionDefs`, whose pure dependency chain is `TriangleDefs → ParityDefs → DNADefs → Defs`. No result proofs are imported. Solution shares those definitions, imports Main, and supplies the exact corresponding library result. The generator checks unique names, complete public coverage and exact copied headers, stopping at the first proof delimiter even for inline proofs.

Before external submission:

```sh
python checks/verify.py
python checks/verify_dna.py
python checks/verify_collision.py
python checks/verify_parity.py
python checks/verify_full_collision.py
python lean/scripts/sync_targets.py --check
python checks/static_review.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FourCycleCalibration/comparator.json
```

Use the standard Comparator sandbox. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Runtime axiom inspection remains pending. Intentional Challenge holes are separate from complete proof-library/Solution drafts.

The statistical target is explicitly conditional on six or seven Hoeffding tail bounds. Generic graph transport and the external concentration theorem are not formalized. The local CFN laws, pairwise collision, fourth-moment identities, deterministic certificates, DNA kernel/distance identities, exact star criterion, full-CFN collision family, finite alignment likelihood equality and finite common-law risk lower bound are explicit. Graph profile identification uses the transparent displayed-tree reductions documented in the paper; a general graph model is not formalized.

The rendered and visually reviewed 13-page PDF is included in `submission.zip`, together with the final source files and file-level `manifest.json`. `submission.sha256` records the archive hash. Recreate the deterministic archive with `python checks/package.py`. Static source checks and archive hashes do not establish kernel acceptance.
