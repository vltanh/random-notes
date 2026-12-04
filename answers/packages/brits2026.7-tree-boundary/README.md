# Tree-valued boundary distributions of level-one networks

This partial answer to `brits2026.7` characterizes when a fixed JC, K2P or K3P level-one displayed-tree mixture on the transition boundary has a single-tree distribution. It constructs the comparison tree and its channel spectra, and decides whether a specified comparison topology can realize the same distribution.

The exact five-sunlet example produces a tree topology absent from both displayed trees. The general intersection of two models outside the tree-valued slice remains open.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and scope audit](docs/RESEARCH.md)
- [Exact arithmetic implementation](src/boundary_trees.py) and [synthetic checks](checks/verify.py)
- [Draft Lean source and Palomar package](lean/README.md)
- [Standalone source archive](BoundaryTrees-source.tar.gz) and [complete package](submission.zip)

Run `python checks/verify.py` from this directory. The implementation takes a valid binary level-one input with its cycle decomposition supplied. It returns exact rational squares of all effective eigenvalues for rational input. Four Lean proofs remain unfinished. Lean and Comparator compilation are deferred.
