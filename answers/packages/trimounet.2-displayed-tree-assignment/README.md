# Assigning loci to displayed trees of a level-1 network

Draft partial answer to [trimounet.2](../../../questions/trimounet.2.json). The algorithm finds every optimal assignment of a locus to a displayed tree under any sum of triplet or quartet losses. It supports incomplete loci, evaluates both forced parent choices, and accepts local alignment fit scores. A separately calibrated held-out test concerns reticulations with distinct guiding triplets under the displayed-tree coalescent model.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Research record](docs/RESEARCH.md)
- [Prototype](src/assignment.py) and [exact synthetic checks](checks/verify.py)
- [Lean draft](lean/README.md) and [source bundles](SUBMISSION.md)

Run `python -B checks/verify.py` from this directory using Python 3.10 or later and its standard library. Full-alignment likelihood maximization and general reticulation classification are outside the draft's result. Lean and Comparator compilation are deferred.
