# A controlled nucleotide diagnosis of pplacer's gamma scaling failure

This draft answers `scampp-fasttree.1`, posed by Gillian Chu and Tandy Warnow in Section 4, p. 8 of [SCAMPP+FastTree](https://doi.org/10.1093/bioadv/vbad008). Supplement §4, p. 15 describes the distinction between the four-rate RAxML mixture and one-rate-per-site FastTree CAT20 input.

The gamma scaler in stock pplacer includes the exponent of zero in its maximum. A zero category can consequently suppress scaling of positive categories. Pierre-Alain Chaumeil and Donovan H. Parks identified the defect and implemented the correction in [gPlace](https://cmc-aau.github.io/gPlace/models.html#pplacer-s-gamma-underflow-on-large-trees). This package gives the threshold argument, shows how the pinned gamma quantile cutoff can create a zero category directly, and isolates the failure on matched, synthetic nucleotide inputs. Every corrected likelihood at the reported 1,024-tip coordinates agrees with independent log-space pruning within 0.00000005 log units. The paper distinguishes this failure from memory exhaustion. The study's historical parameter files and full runs were outside the replay.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python pruning reference](checks/reference.py), [standard-library checks](checks/verify.py), [native replay](checks/native.py), and [verified native output](checks/native-results.txt)
- [Lean definitions](lean/GammaScaling/Main.lean), [Palomar challenge](lean/palomar/GammaScaling/Challenge.lean), [solution draft](lean/palomar/GammaScaling/Solution.lean), and [source archive](submission/palomar-submission.tar.gz)

## Replay

Run the standard-library checks from this directory with Python 3.10 or later.

```sh
python3 checks/verify.py
```

Optional native replay uses the Linux x86-64 binary for [pplacer v1.1.alpha19](https://github.com/matsen/pplacer/releases/tag/v1.1.alpha19). The release ZIP `pplacer-linux-v1.1.alpha19.zip` has SHA-256 `9131b45c35ddb927f866385f149cf64af5dffe724234cd4548c22303a992347d`. The binary identifies source commit `807f6f3b396a1722da38d4670849b3999e41a173`. Supply an output directory under your scratch space.

```sh
python3 checks/native.py --pplacer /path/to/pplacer --output /path/to/scratch/placement-replay
```

For the corrected and legacy policies in the same executable, pass `--gplace-python /path/to/venv/bin/python`. The replay used Python 3.14.10 with `gtdb-gplace==0.1.2`, `numpy==2.5.5`, and `tqdm==4.67.1`. The manylinux x86-64 gPlace 0.1.2 wheel has SHA-256 `730187241f594afbbd5e15fb6bd90f0c828e047d5b7fc60fd9f5872d8c8c5c7d` and the source tag points to commit `3221b7d891da08e4c2c562bd461430a666eda25e`. The finite-category rates in the independent scorer are pinned to this release's pplacer-compatible GSL discretization. Only the native replay uses external executables. Its synthetic inputs and logs are written under `--output`.

## Lean and archive

Lean is pinned to `v4.37.0-rc1`, Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and the remaining dependencies to `lean/lake-manifest.json`. Three solution proofs are unfinished. The Challenge has the corresponding six deliberate placeholders. The Lean statements model finite exponent eligibility, exact propagation and scale algebra, positivity of pruning, and the mixture identity. The native programs and binary64 replay are checked with the Python scripts. Lean and Comparator execution are deferred.

```sh
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The-Anh Vu-Le directed the research, with OpenAI Codex assistance. This numerical analysis and synthetic fixture were produced for this question. The shared-exponent diagnosis and correction are due to Chaumeil and Parks. See the paper for the primary sources and their specific roles.
