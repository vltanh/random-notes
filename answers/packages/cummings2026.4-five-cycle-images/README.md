# Exact stochastic images for quintet five-cycles

Draft partial answer to [cummings2026.4](../../../questions/cummings2026.4.json). The tests decide membership in each of the nine rooted five-cycle models of Cummings et al. Table 4 over their entire open stochastic domain. A passing test reconstructs the unique five visible parameters for that fixed root.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Research and verification record](docs/RESEARCH.md)
- [Membership and recovery prototype](src/images.py) and [exact checks](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone Palomar archive](SUBMISSION.md)

Install the versions in `checks/requirements.txt`, then run `python -B checks/verify.py` here. With `src/` on the Python import path, `recover(j, probabilities)` accepts exact rational probabilities in the source's Table 1 order and returns the visible parameters or `None`. The three inherited coordinate templates are included with their source attribution. Palomar source stands alone. Lean and Comparator compilation are deferred.
