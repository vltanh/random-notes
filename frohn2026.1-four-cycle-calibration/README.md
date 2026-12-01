# Population failure and calibration of the DC quartet classifier

**Question:** `frohn2026.1` — extension of the CFN sequence-length analysis to DNA models.

**Overall status: Partial.** Scoped result: **Claimed** complete local population classification, strict failure family, exact pairwise and full-CFN-law obstructions, and calibrated pair-gap/fourth-moment certificates. Lean proofs are source-reviewed **uncompiled drafts**.

## Main findings

For the source's actual Algorithm 2 on any positive CFN four-cycle, write the three correlation products as `P*X, P*Y, P*Z`, with `Z < X,Y`. It returns the correct cycle exactly when

`X² > Y*Z` and `Y² > X*Z`.

The opposite strict region returns a singleton tree. Equality inserts all three incompatible trivial profiles. The result includes arbitrary positive cycle and pendant edge parameters.

An exact positive-edge witness has every cycle and pendant fidelity `1/2`, inheritance `1/10`, and actual products

`13/2560, 37/2560, 10/2560`.

Because `13² < 37*10`, the source returns only `03|12`, although both `01|23` and `03|12` are displayed. The failure persists on an open parameter neighborhood. An infinite equal-edge family is also characterized exactly. JC corrected distances have the same gap ordering, so the issue precedes any unchanged extension to JC, K2P or K3P.

## Local repair

Let `G` be the middle correlation product minus the smallest. For six Hamming errors bounded by `η`, the product-gap error is at most `8η`.

- `Ghat > 8η` certifies a cycle under the ordinary-tree/single-positive-four-cycle promise.
- `Ghat ≤ 8η` is **inconclusive**.
- Every cycle with true gap `>16η` is detected.
- Excluded-pair recovery and conditional tree-split recovery have explicit ordering margins.

Six Hoeffding premises give risk at most `12 exp(-2kη²)` by a formalized finite union bound. Hoeffding itself and arbitrary graph probability transport are credited external background. There is no repaired global DC theorem and no ILS result.

## A limit of pairwise data and an expanded repair

A positive triangle with a two-leaf cherry below its hybrid and a positive four-cycle have different quartet profiles but identical population pairwise correlations:

`(1/196, 1/28, 1/28, 1/28, 1/28, 1/100)`.

Their full site laws differ: fourth sign moments are `1/19600` and `1/400`. Thus exact pairwise summaries cannot always determine the quartet profile across the full allowed class. This does not assert full-sequence nonidentifiability.

Adding the fourth sign moment gives `T = M4 − max(pair products)`. It is positive on a positive four-cycle and nonpositive on an ordinary tree or the stated triangle family. The underlying Fourier identity is established prior work, explicitly credited in the paper. With all seven relevant frequency errors at most `η`, the score error is at most `6η`. The executable certifies a cycle type when `That > 6η`; it identifies the omitted pairing only when the observed pair-gap certificate also succeeds. Otherwise the corresponding result is inconclusive. Seven assumed Hoeffding bounds give risk at most `14 exp(-2kη²)`.

## A separate full-CFN obstruction

Every positive four-leaf CFN star distribution has two realizations by all-positive single-triangle networks with different singleton quartet profiles. The paper gives an exact scalar criterion and explicit positive parameters for the entire star family. A compact rational witness uses cycle fidelities `1/64, 64/65, 64/65`, downstream fidelity `1/4`, inheritance `1/2`, and pendants `(4/5,4/5,1/10,1/10)`. It equals the full star law with all four fidelities `1/10`; exchanging leaves 1 and 2 preserves that law and changes the displayed split.

These two CFN laws assign the same likelihood to every finite alignment. Under their common normalized law, any decoder has error at least `1/2` on at least one member of the pair. This rules out universal recovery on the unrestricted positive CFN class. It is nongeneric and does not assert JC full-law nonidentifiability. Exact CFN mixture mimicking is established prior work, credited to Matsen and Steel; this construction enforces the shared parameters of the source's network model.

## Deliverables

- [Draft paper (PDF)](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [CFN definitions](lean/FourCycleCalibration/Defs.lean), [literal model](lean/FourCycleCalibration/Model.lean), [complete phase analysis](lean/FourCycleCalibration/Phase.lean).
- [Deterministic repair](lean/FourCycleCalibration/Repair.lean), [conditional risk transfer](lean/FourCycleCalibration/Risk.lean), [DNA kernel and distance identities](lean/FourCycleCalibration/DNA.lean), [triangle collision](lean/FourCycleCalibration/Triangle.lean), [fourth-moment certificate](lean/FourCycleCalibration/Parity.lean), [full CFN collision family](lean/FourCycleCalibration/FullCollision.lean).
- [Exact calculator](code/calibrate.py), [site-law checks](checks/verify.py), [DNA checks](checks/verify_dna.py), [collision checks](checks/verify_collision.py), [parity checks](checks/verify_parity.py), [full-law checks](checks/verify_full_collision.py).
- [Research and source audit](RESEARCH.md), [verification record](VERIFICATION.md), [result status](STATUS.md), [Palomar handoff](SUBMISSION.md).
- Deterministic submission archive `submission.zip`, file-level `manifest.json`, and archive checksum `submission.sha256`.

## Reproduce

```sh
python checks/verify.py
python checks/verify_dna.py
python checks/verify_collision.py
python checks/verify_parity.py
python checks/verify_full_collision.py
python code/calibrate.py --witness --eta 1/10000
python code/calibrate.py --fasta four_sequences.fasta --partition AG --eta 1/1000
python lean/scripts/sync_targets.py --check
python checks/static_review.py --sources-only
```

The calculator uses exact fractions. Inputs must be four equal-length, fully observed binary or DNA sequences. Choose one DNA partition before seeing the data; simultaneous use of all three characters needs a larger joint error bound. The calculator reports a cycle certificate or an inconclusive result and never infers a tree from absence of a certificate.

## Verification boundary

The 99 public theorem statements have independent Challenge/Solution copies and a pinned Lake project. Proof-library and Solution sources have no admissions or custom axioms. The 13-page PDF was rendered and visually reviewed; static checks cover the target inventory, copied headers, metadata, dependency pins and future audit inventory. The deterministic archive includes the paper and proof sources with file-level hashes. Compilation, elaboration, kernel checking, runtime axiom inspection, Comparator, NanoDa, external Palomar submission and human expert review have not run.

The open-region classifier failure, pairwise-only collision, and separate full-CFN collision have different scopes. The full-law family prevents universal recovery across the unrestricted positive CFN class, while generic identifiability and unreduced DNA inference remain open here. Common subtree attachment preserves full-law equality; that graph-extension consequence is explained in prose and is outside the Lean graph boundary.

## Credits

Research directed by The-Anh Vu-Le; manuscript, code and draft proofs prepared and reviewed by OpenAI Codex agents. Apache-2.0, following the repository layout.
