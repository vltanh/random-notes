# A linear-pass distance query for a calibrated copy-number model

Draft answer to `zampinetti2026.6`, the request for affordable model-based copy-number distances in SRNJ's on-demand pair regime. [Zampinetti et al., Conclusion, pp. 26–27](https://doi.org/10.64898/2026.07.30.739152).

The estimator uses the published SCONCE2 pair model with common calibrated evolutionary rates and bin-specific read calibrations. It preprocesses each cell once and uses a linear pass and scalar bisection for a requested pair. It returns the shared time, both terminal times and their sum. The finite-data intervals account for dependent genomic windows, variable read calibration and arbitrary initial hidden law. The scope is the calibrated model; estimating the input rates and accounting for model misspecification are separate. [Hui and Nielsen, Eqs. (2)–(11)](https://doi.org/10.1186/s12859-022-04890-w).

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Estimator](checks/pair_moments.py), [synthetic input](checks/input.json), and [verification](checks/verify.py).
- [Lean definitions](lean/PairMoments/Defs.lean), [theorem targets](lean/PairMoments/Main.lean), and [standalone Palomar archive](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
python3 checks/pair_moments.py checks/input.json
```

Inputs supply common evolutionary rates, a positive minimum terminal time, a finite maximum total time, and ordered counts per cell. The negative-binomial law uses a positive shape and probability between zero and one for each copy state. Each cell may use one calibration or one per window. Cutpoints can be supplied or chosen using known calibration only. The method uses disjoint adjacent windows and ignores an unmatched final window on each chromosome. The optional `chromosome_lengths` array enables separate independent genomic chains. A pair error budget applies to a fixed pair, with a simultaneous-budget rule for adaptive queries in the manuscript. An empty finite-data band appears as `null`. The implementation uses floating point; its statistical bound is proved in real arithmetic. The optional native adapter replay uses the revision and environment documented in the source audit.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All seven theorem targets have unfinished proofs. Lean and Comparator runs are deferred.

Vittorio Zampinetti, Harald Melin, Alva Hallin and Jens Lagergren posed the question. Sandra Hui and Rasmus Nielsen developed SCONCE2. The-Anh Vu-Le directed this research. OpenAI Codex (GPT-6.2) assisted with the source audit, proofs, estimator, tests and Lean draft. Apache-2.0.
