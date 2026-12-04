# Selective and simultaneous quartet tests for a data-dependent guide tree

Partial answer to `ectoblob.7`. A five-taxon example shows exact distortion of an ordinary quartet test when the same gene trees select the guide. The draft gives exact conditional star and T1 tests for a four-taxon guide, Gaussian conditional tests for a fixed family of candidate guides on more taxa, and an exact simultaneous alternative for arbitrary data-dependent guide and quartet selection.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Reference Python](selective_quartets.py), [inputs](examples/), and [checked results](checks/results.json)
- [Lean draft](lean/SelectiveQuartets/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz) with [checksum](submission/SHA256SUMS)

Run with Python 3.11 or later. The scripts use the standard library.

```sh
python3 selective_quartets.py examples/local-counts.json
python3 selective_quartets.py examples/guide-selection.json
python3 checks/verify.py
```

For four taxa, provide `counts` in a fixed priority order. For a multi-quartet guide, list the fixed candidate guides and the observed locus profiles. Each profile has a positive integer multiplicity `count` and a vector of `splits` in the same quartet order as the guides. Use `0`, `1`, and `2` for resolved topologies and `null` for a missing or unresolved target at a particular locus. The target quartet index is zero-based. The output includes exact finite-sample marginal and simultaneous tests, plus Gaussian selective tests and the corresponding truncation intervals when defined.

The Gaussian selective tests condition on a guide maximizing quartet support in the supplied candidate set. Their validity for locus data is asymptotic. The simultaneous option uses the full family of star and T1 tests declared by the fixed quartet list and remains valid after arbitrary guide selection. In the five-taxon example the selected guide has an exact tie, so two Gaussian selection intervals have zero probability and the driver reports the finite alternative.

Seven Lean theorem bodies remain unfinished. The draft states the count-selection window, finite conditional tail bounds, the score slice, the bias witness counts, and a finite simultaneous bound. The continuous Gaussian and plug-in limit proofs are in the manuscript. Lean and Comparator compilation were deferred.

John A. Rhodes, Elizabeth S. Allman, Cécile Ané, and Hector Baños posed the question. The-Anh Vu-Le directed this work with OpenAI Codex assistance.
