# Verification

The checker compares 2,901 exact rooted Gram determinants with the clade-size formula and verifies four history sums by exhaustive enumeration. It checks 1,069 explicit unrooted split-coordinate boxes and Gram determinants, and compares 54 envelope masses with independent numerical quadrature.

The seeded sampling regressions use 24,000 rooted star draws to check the radius and balanced-shape laws under both references, 500 arbitrary-center draws, and 300 unrooted draws checked by the four-point criterion. Sampling diagnostics corroborate the exact-analysis results. They do not replace them.

The TeX was rendered into the accompanying PDF. Seven matching draft Lean statements cover radial normalization, the envelope and rejection identity, quotient Gram determinant, weighted-history recurrence, and the unrooted coordinate box. Proofs use `sorry`. Lean and Comparator were deferred.
