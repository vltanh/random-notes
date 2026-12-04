# Cubic nonadaptive testing of full quartet consistency

This draft answers lin2026-strong.2 with a polynomial-time nonadaptive one-sided tester using \(O(\varepsilon^{-3}\log(1/\delta))\) quartet queries. The sample consists of a fixed-anchor cache and independent verification quartets. It accepts every tree-derived complete input.

- [Paper](docs/paper.pdf), [TeX source](docs/paper.tex) and [primary literature audit](docs/RESEARCH.md)
- [Tester implementation](src/anchor_quartets.py) and [exact synthetic checks](checks/verify.py)
- [Lean draft](lean/README.md), [standalone source package](AnchorQuartets-source.tar.gz) and [complete archive](submission.zip)

Run the checker with Python from this directory. Four Lean proofs remain unfinished. Lean and Comparator compilation were deferred.
