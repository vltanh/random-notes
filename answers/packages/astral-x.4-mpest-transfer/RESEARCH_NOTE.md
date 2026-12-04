# Source and scope

Saha and Bayzid's ASTRAL-X Discussion, p. 40, asks to transfer
computational principles to other coalescent summary methods.
Sections 2.4 and 2.10 describe compact tree coordinates,
preprocessed intersections and independent weight calculation.
The MP-EST case here uses compact interval coordinates, independent
counting tasks and grouped score evaluation on a fixed topology.
[ASTRAL-X](https://doi.org/10.64898/2026.07.31.742122)

Liu, Yu and Edwards, Equations (5)–(8), define the MP-EST
multinomial kernel with two equal discordant probabilities
and a path sum for the induced rooted triple's branch length.
The coefficient omitted in the evaluator is data-only. Their
discussion after Equation (8) notes that a branch can become
infinite when the relevant observations all agree. The new
criterion handles each observable edge with arbitrary
coverage and also gives a finite optimizer's box.
[MP-EST](https://doi.org/10.1186/1471-2148-10-302)

At MP-EST source commit
`bfadbfaddfc2661da7f000909008271a124eeec0`,
`TriplesFreq` and `TriplesFreqInatree` assemble the
`triplematrix` allocated with one four-counter row for each
species triple. `Loglikelihood` scans all rooted species
triples. `LogBinomialP` returns the same concordant and
discordant kernel, flooring away from probability 1 when
rounding produces exactly 1. The reference evaluates the
analytic log form for finite lengths. The native program
also supports features outside the package's single-copy
binary model.
[Pinned native source](https://github.com/lliu1871/mp-est/blob/bfadbfaddfc2661da7f000909008271a124eeec0/src/mpest.c)

The logarithmic range queries use the wavelet matrix of Claude,
Navarro and Ordóñez, §4. All-state exact and topical PR
searches found no prior ASTRAL-X design transfer to MP-EST.
PR #1727 documents MP-EST's existence and branch-length objective
as an answer to Degnan et al.'s modeling question. QRAFT is
another scalable quartet-based method and uses a distinct
divide-and-conquer regrafting strategy.
[Wavelet matrix](https://doi.org/10.1016/j.is.2014.06.002)
[Earlier MP-EST literature PR](https://github.com/vltanh/phylogenetics-open-questions/pull/1727)
[QRAFT preprint](https://doi.org/10.64898/2026.11.05.764586)

The draft addresses exact scoring and branch-length fitting for
a supplied species topology. Native topology search and treatment of unresolved and
multi-allele genes are separate implementation tasks. The objective-gap bound is a mathematical
inequality; the reference evaluates it in floating point.
