# Sharp endpoint testing for two-leaf species trees with variable rates

This package answers [hill2025.1](../../../questions/hill2025.1.json). Hill and Roch ask whether a positive lower bound on the mutation rate leaves an order $f^{-2}$ lower bound on the number of loci required to distinguish two species tree heights $d$ and $d-f$.

For a positive Lipschitz rate density $g$ on $[a,b]$, $a>0$, the observed scaled gene height has a common-support contribution that makes the optimal fixed-error order $d/(f^2\log(1/f))$, uniformly over baseline heights bounded below. This includes the source's uniform rate example and refutes the proposed general lower bound. The exact order for fixed finite site counts and fixed baseline height is $f^{-2}$.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior work audit](RESEARCH_NOTE.md)
- [Numerical checks and Lean target status](VERIFICATION.md)
- [Draft Lean definitions](lean/EndpointTesting/Model.lean) and [theorem statements](lean/palomar/EndpointTesting/Solution.lean)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)
