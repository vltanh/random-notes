# Certificates and a disk-dual model for the minimum-face COOP problem

For phipps2012.1, a rational instance has a polynomial-size rational realization certificate whenever it is feasible. The paper gives a bounded exact search over rotation systems and shortest-path trees. It also reformulates the optimum as the minimum number of hidden vertices in a disk-embedded graph whose interval terminal-cut values equal the input metric. The general hardness classification remains open. [Phipps and Bereg, §§1 and 6](https://doi.org/10.1109/TCBB.2011.109)

The result uses the source convention that the taxa are leaves in a prescribed circular order. The disk-dual equivalence allows nonnegative edge lengths. The certificate proof also covers a strict positivity requirement. The 2026 disk realization preprint of Chen, Pylyavskyy and Tan minimizes edges and gives a complementary computable lower bound on the face objective. [Chen, Pylyavskyy and Tan, Theorems 1, 23 and 36](https://arxiv.org/abs/2607.02883v2)

## Run

The Python implementation uses only the standard library. Its input lists graph edges as triples of endpoints and rational lengths, vertex rotations as cyclic lists of darts, and the ordered terminals. Darts 2e and 2e+1 correspond to the two directions of edge e in the input order.

```sh
python3 checks/boundary_dual.py checks/example.json
python3 checks/verify.py
```

The converter computes the boundary distances as exact interval minimum cuts. The verifier independently checks primal and reconstructed shortest-path distances, the number of dual hidden vertices, and the minimum source sides of the cuts on 104 embeddings and 2,582 terminal pairs.

## Artifacts

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact implementation](checks/boundary_dual.py), [example](checks/example.json), and [independent checks](checks/verify.py)
- [Lean definitions](lean/CoopMinimumFaces/Defs.lean) and [draft statements](lean/CoopMinimumFaces/Main.lean)
- [Challenge](lean/palomar/CoopMinimumFaces/Challenge.lean), [Solution](lean/palomar/CoopMinimumFaces/Solution.lean), [Comparator](lean/palomar/CoopMinimumFaces/comparator.json), and [Palomar metadata](lean/palomar/CoopMinimumFaces/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Six Lean proof bodies remain unfinished. These cover the normalized size bound, the absolute size bound, the potential certificate, nested minimum cuts, the face/hidden-vertex equivalence, and the lower bound from edge count. The bit-complexity and exhaustive-search results remain at manuscript level. Lean and Comparator compilation were deferred. Lean is pinned to v4.37.0-rc1 and Mathlib to 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed the contribution. OpenAI Codex assisted with the proofs, code, manuscript, and draft formalization.
