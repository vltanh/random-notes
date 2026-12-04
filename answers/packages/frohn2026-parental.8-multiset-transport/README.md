# Weighted parental parsimony with internal observations

Question `frohn2026-parental.8` asks how to extend parental parsimony beyond binary, tree-child networks with leaf observations and Hamming cost. This package gives an exact finite formulation for arbitrary rooted DAGs, internal state observations, and nonnegative transition costs. Each observation at an internal vertex requires a specified state to occur there. The model also permits integer lower bounds on the number of copies carrying that state.

The formulation counts state multiplicities at vertices and assigns them with an integer transportation table on each arc. It recovers an optimal parent-path realization without constructing the full unfolding. For unweighted Hamming cost and state-membership pins, a duplicate-removal argument gives the simpler state sets. Two exact examples show why multiplicities can be essential under other costs. A common star metric gives optima four and five, and weighted Hamming gives optima one and (M) for any (M>1), where the larger value imposes distinct states. Fixed alphabet size and bounded moral-graph width also give an exact dynamic program over the bounded multiplicity vectors.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Source and related-work audit](SOURCE_AUDIT.md).
- [Python transport solver](src/weighted_pps.py) and [independent checks](checks/verify.py). Install `checks/requirements.txt` in a Python 3.11 or newer environment, then run `python checks/verify.py` from the package root. The checker uses explicit root-path trees and exact rational arithmetic for independent small-instance optima. The practical transport solver uses a floating-point MILP backend and reconstructs the witness and its rational cost.
- [Lean definitions](lean/MultisetPPS/Defs.lean) and [draft statements](lean/MultisetPPS/Main.lean). The pinned source includes four unfinished proofs. Lean compilation and Comparator are deferred.
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [SHA-256 checksum](submission/SHA256SUMS). Regenerate the Palomar targets with `python checks/sync_palomar.py` and the archive with `python checks/package_submission.py`.

Martin Frohn posed the question. Leo van Iersel, Mark Jones and Celine Scornavacca introduced the parental-tree formulation and proved the original Hamming duplicate-elimination lemma. OpenAI Codex derived the extension and checked the examples under vltanh’s direction.
