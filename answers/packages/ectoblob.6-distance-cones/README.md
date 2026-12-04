# Calibrated distance tests for ECToBlob

Draft answer to [ectoblob.6](../../../questions/ectoblob.6.json). It gives finite-valid p-values for mean-distance and log-det star and positive-gap cut tests, and proves consistency for Bonferroni ECToBlob when the population contrast geometry holds. A grafted ultrametric example supplies an obstruction to unrestricted four-point log-det cuts.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and verification record](docs/RESEARCH.md)
- [Distance tests](src/distance_tests.py) and [synthetic checks](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone Palomar source](SUBMISSION.md)

Run `python -B checks/verify.py`. The distance input ordering is ab, cd, ac, bd, ad, bc. Use no gap for the star test and a positive gap for the specified cut. For weighted log-det, provide six weighted pair-pattern tables and the effective sample size computed from the independent block weights. The code uses rational matrix elimination and floating-point score evaluation. The statistical guarantee is for exact mathematical scores and the paper's post-star selection. Lean and Comparator compilation are deferred.
