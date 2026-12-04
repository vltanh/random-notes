# Exact costs of ordinal LCA layers

For `ebert2026-constraints.3`, the package gives sharp bounds on
reticulation counts, level and extra leaves for layers of incomparable
hardwired LCAs sharing one focal leaf. A split-and-merge construction
attains these costs and satisfies the native constraints in all three
forbidden modes of the source.

The proof is in [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
The [source audit](docs/RESEARCH.md) records the comparison with
earlier work. The constructor and verifier use only the Python
standard library.

```sh
python checks/verify.py
python src/ordinal_layers.py 3 1 4
python src/ordinal_layers.py 3 1 4 --mode binary --extra-leaves 0
python src/ordinal_layers.py 3 1 4 --mode nonbinary-normal
python checks/build_submission.py
```

Widths are ordered from top to bottom. The first example has five
reticulations, level three, and three additional leaf labels.
The second has the same counts without additional leaves, allowing
reticulation stacks. The third permits higher reticulation in-degree
and needs two reticulate vertices, of total indegree excess five.
Output includes the graph, native required and forbidden constraints,
and path-union certificates.

The pinned standalone Lean and Palomar source contains four unfinished
proofs. Lean and Comparator compilation were deferred.
