# Polynomial-query tolerant testing of full quartet consistency

This draft answers `lin2026-strong.4`. For any two positive tolerance thresholds it estimates normalized distance to tree consistency with a number of quartet queries independent of the number of taxa and polynomial in the inverse threshold gap. The estimator uses the exact maximum agreement score on sampled taxon positions.

The bound is \(O(g^{-24}\log^8(2/g)\log(1/\delta))\) for threshold gap \(g\) and error probability \(\delta\). An adaptive lower bound is \(\Omega(e_2 g^{-2}\log(1/\delta))\) for thresholds \(0<e_1<e_2<2/3\) and sufficiently large populations. The query upper bound uses nonadaptive sampling. The exact sample solver takes exponential time in the sample size.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Prior work and verification scope](docs/RESEARCH.md)
- [Estimator](src/tolerant_quartets.py) and [exact synthetic checks](checks/verify.py)
- [Lean draft](lean/README.md), [standalone source](TolerantQuartets-source.tar.gz) and [complete archive](submission.zip)

The reference estimator takes a sample size and an odd repetition count. The paper gives their sufficient asymptotic bounds. Run `python checks/verify.py` for the exact small-instance checks. Four Lean proofs remain unfinished. Lean and Comparator compilation were deferred.
