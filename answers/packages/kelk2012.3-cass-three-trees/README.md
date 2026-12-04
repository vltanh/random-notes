# A three-tree counterexample to level optimality of CASS

This draft resolves `kelk2012.3` negatively. Three distinct rooted binary trees on eight taxa have a softwired cluster union of optimum level three. CASS first returns a solution at level four. The cluster incompatibility graph is connected and the family is separating, so the same result holds for CASS-DC. [Kelk, Scornavacca and van Iersel, Sections 7 and 8](https://doi.org/10.1109/TCBB.2011.128)

```text
(((1,2),(3,4)),((5,8),(6,7)));
((2,(5,(4,(1,3)))),(8,(6,7)));
((8,(1,(7,(5,6)))),(2,(3,4)));
```

The union loses only the cluster `{1,5}` from the authors' four-tree counterexample. Their level-three network still represents all 16 clusters. The independent verifier checks the optimality obstruction after each leaf deletion, all six candidate inward sequences at budget three, 4,560 final edge pairs, and a constructive level-four output from Algorithm 1. [Original witness and Appendix A.2](https://arxiv.org/abs/1103.1834) [Original CASS Algorithm 1](https://doi.org/10.1093/bioinformatics/btq202)

## Replay

The independent certificate requires only Python 3.10 or newer.

```sh
python3 checks/verify.py
```

The optional separate replay uses PhyloCass at commit `9adde9de121d663c02e5ed1e55811bcd60789ed0` in cluster mode, with all search caps disabled. Its pinned environment was run with Python 3.14.

```sh
python3 -m pip install -r checks/native-requirements.txt
PYTHONHASHSEED=0 python3 checks/native_replay.py
```

## Artifacts

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Witness](checks/witness.json), [independent certificate](checks/verify.py) and [native cross-check](checks/native_replay.py)
- [Lean definitions](lean/CassThreeTrees/Defs.lean) and [draft statements](lean/CassThreeTrees/Main.lean)
- [Challenge](lean/palomar/CassThreeTrees/Challenge.lean), [Solution](lean/palomar/CassThreeTrees/Solution.lean), [Comparator](lean/palomar/CassThreeTrees/comparator.json), and [Palomar metadata](lean/palomar/CassThreeTrees/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Lean and Comparator compilation were deferred. Six proof bodies are unfinished. They cover the input trees, incompatibility component, deletion obstruction, optimum level, exhaustive negative CASS trace, and constructive level-four return. Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Steven Kelk, Celine Scornavacca and Leo van Iersel posed the question and supplied the four-tree example and level-three network. Leo van Iersel, Steven Kelk, Regula Rupp and Daniel H. Huson developed CASS. The-Anh Vu-Le directed this contribution. OpenAI Codex assisted with the three-tree example, verification, and the manuscript and Lean draft.
