# Average quality of parental parsimony bounds

Frohn asks how the native LP relaxation and ApproxPPS perform on a birth–death tree with uniform random reticulation insertions. For binary characters and reticulation depth one, the draft proves both expected relative errors are (O(rlog n/n)) for (rle n/8). It follows the pinned Ngesh generator's rule of retaining extinct tips and conditions on success of the initial-tree draw. For ApproxPPS the proof concerns Algorithm 2 in the paper.

The native LP has a half-integral optimum after eliminating the subtrees below reticulations. Its additive deficit is at most the reticulation count, with equality already possible on a normal one-reticulation network. The average-case result uses the ordinary Fitch score on the tree above the reticulations and controls how many leaves remain there after insertions.

- [Draft paper](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Exact reduced objectives](src/binary_depth_one.py) and [verification](checks/verify.py). Install the [pinned Python dependencies](checks/requirements.txt) in a Python 3.11 or newer environment and run `python checks/verify.py`. The checker enumerates small topologies, accepted ordered insertions and binary characters, and compares the reduced values with the native IP and LP rows. The finite one-insertion distributions use rational arithmetic and retry to acceptance.
- [Draft Lean](lean/SparsePPS/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz). The five proof placeholders cover native reduction, half-integrality, the additive and sharp bounds, and finite expectation transfer. The simulator height, stopping bound and scoring locality are proved in the paper. Lean compilation and Comparator are deferred.

Martin Frohn posed the question and developed ApproxPPS. Tiago Tresoldi developed Ngesh. OpenAI Codex derived and checked the new results under vltanh’s direction.
