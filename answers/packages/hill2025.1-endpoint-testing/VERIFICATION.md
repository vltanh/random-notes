# Verification

Run `python checks/verify.py` from this package. It uses the Python standard library.

Deterministic quadrature checks the coefficient and bounded remainder at 72 combinations of baseline height, separation, and rate law. It also checks 72 clipped-score moment ratios, 72 support-strip masses, and 18 normalizations. The logarithmic slope across shrinking separation agreed with its theoretical coefficient to relative error below $1.6\times10^{-5}$ in these examples. The leading term has a finite additive correction in normalized units, visible at the tested separations. A separate binomial-mixture calculation uses the exponential waiting time's Laplace transform to check the finite-site quadratic scaling in 36 cases. All observation examples are synthetic. These numerical checks validate selected instances of the formulas.

| Statement | Lean target |
| --- | --- |
| Sharp, uniform Hellinger expansion | `hellinger_endpoint_expansion` |
| Two-sided testing complexity for observed heights | `scaled_sample_order` |
| Clipped statistic attains the testing bound | `clipped_test_attains_order` |
| Fixed site count gives the quadratic testing order | `fixed_site_count_order` |
| Growing finite site count can attain the height experiment's regime | `growing_site_count_attains_scaled_order` |

All five targets in `Solution.lean` have unfinished proofs marked `sorry`. The separate challenge mirrors their statements. The Lean draft uses a density specified on the compact support interval, integrating only over that interval. It expresses fixed-error testing orders by uniform upper and lower bounds on sample size. The finite-site formalization represents the sufficient count experiment. Corollaries for particular height sequences and ancillary endpoint-strip calculations appear in the manuscript. Lean compilation and Comparator were deferred by request.
