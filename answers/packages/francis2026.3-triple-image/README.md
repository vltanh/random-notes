# Recognizing the complete rooted-triple image of normal networks

This draft answers francis2026.3. A greedy peel and checked replay recognizes exactly the complete rooted-triple tables of binary normal networks without near reticulations. It returns the unique realization when it succeeds. The proof gives an \(O(n^7)\) time and \(O(n^3)\) space bound with indexed membership and cubic display checks, independent of network level.

- [Paper](docs/paper.pdf), [TeX source](docs/paper.tex) and [primary-source audit](docs/RESEARCH.md)
- [Recognizer](src/triple_image.py) and [exact synthetic checker](checks/verify.py)
- [Draft Lean](lean/README.md), [standalone Palomar source](TripleImage-source.tar.gz) and [full archive](submission.zip)

The prototype uses nonnegative integer labels. Run the Python checker from this directory to replay the examples and exhaustive small cases. The complete-table decision is separate from extending a partially observed triple set. Four Lean proofs remain unfinished. Lean and Comparator compilation were deferred.
