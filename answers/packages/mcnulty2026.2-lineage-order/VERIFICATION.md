# Verification

From the package root run `python checks/verify.py --maximum-leaves 25`. This computes 2,090 nonconstant upper tail polynomials across 132 adjacent splits up to 25 leaves. Their 294,556 Bernstein weights are exact and nonnegative. Each tail polynomial is also obtained independently by subtracting upper tails of the two count convolutions. The checker verifies 23 polynomial identities between ordinary and tagged-survival mass and checks the no-coalescence exponent against the exact highest-count coefficients.

The conditional-survival comparison computes $1/128$ and $191/24256$ exactly, with increase $3/48512$. The two corresponding probabilities of count four are positive at $q=1/2$, so the ratios are well-defined. [Recorded results](checks/results.json)

The code works in the variable $q=e^{-t}$. The certificate proves nonnegativity for the full interval $0\le q\le1$, including the limits at zero and infinite branch length. The default invocation runs a quick check of 588 tails through 17 leaves. [Quick check results](checks/quick-results.json)

The TeX source was rendered to PDF. The standalone archive includes code, reproducible checks, proof draft and exact immutable Lean and mathlib pins. The eleven Lean statements include the finite order target, weighted comparison argument, kernel algebra, highest tail, and conditional obstruction. All bodies remain `sorry`, and Lean and Comparator were deferred as requested. The pathwise coupling itself is proved in the manuscript.
