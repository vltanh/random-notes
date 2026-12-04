# ECToBlob quartet conditions under common and correlated inheritance

Draft answer to [ectoblob.2](../../../questions/ectoblob.2.json). It establishes the source's quartet conditions under common inheritance and generically under correlated inheritance with the source's no-anomaly restriction. The sign-free cut criterion works generically even on anomalous parameter regimes. The known unrestricted anomaly has a strictly positive-length explicit family.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and verification record](docs/RESEARCH.md)
- [Exact quartet evaluator](src/quartet.py) and [synthetic checks](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone Palomar archive](SUBMISSION.md)

Run `python -B checks/verify.py`. The exact evaluator uses four labeled lineages on a supplied binary-hybrid ancestral network and computes the first-coalescence quartet law using rational attenuations and Dirichlet moments. Lean and Comparator compilation are deferred.
