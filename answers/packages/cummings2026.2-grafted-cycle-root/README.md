# Rooting a unicyclic network with transversal quintets

Draft partial answer to [cummings2026.2](../../../questions/cummings2026.2.json). For a binary species network with a single cycle of length at least five, quintet concordance factors generically determine the full rooted topology. With the semidirected topology known, adaptive transversal quintets locate the root's cycle region in logarithmically many queries. In the root-side attachment, varying one representative gives the exact root edge.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Prior-work and verification record](docs/RESEARCH.md)
- [Root-edge prototype](src/root_edge.py), [synthetic census](checks/verify.py) and [exact CF replay](checks/replay_quintets.py)
- [Lean draft](lean/README.md) and [standalone Palomar archive](SUBMISSION.md)

Run `python -B checks/verify.py` without third-party Python dependencies. To replay exact source CF vectors, use the versions in `checks/requirements.txt` and run `python -B checks/replay_quintets.py PATH_TO_FIVE_CYCLE_IMAGES` with the package from [the pinned image solver](https://github.com/vltanh/phylogenetics-open-questions/tree/aab182797c110e99ec09815d862e86a06aecd506/answers/packages/cummings2026.4-five-cycle-images). The core reconstruction and Palomar source stand alone. Lean and Comparator compilation are deferred.
