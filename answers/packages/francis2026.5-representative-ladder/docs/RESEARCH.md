# Source audit for francis2026.5

- Francis and Semple Section 1 p. 2 ask for a method that constructs a
  representative normal network from a collection of rooted triples.
  The immediately preceding discussion explicitly includes contradictory
  triples. It leaves the objective open. Their complete-data
  reconstruction theorem has a narrower input and output class.
  [Version of record](https://doi.org/10.1007/s00285-026-02483-2)
- Byrka, Gawrychowski, Huber and Kelk establish the conditional
  expectation relabelling principle in Theorem 1. They explicitly
  discuss weighted triplet sets. Theorem 3 guarantees 0.61 coverage
  for level-two networks. Their illustrated level-two chain can have
  a root shortcut when side B carries no leaf, and its theorem does
  not require normality. The new normal ladder has growing level.
  [Journal paper](https://doi.org/10.1016/j.jda.2009.01.004) ·
  [Author version with Figure 5](https://arxiv.org/abs/0710.3258)
- LEV1ATHAN uses heuristic level-one optimization for general rooted
  triplet inputs and gives a guarantee for dense realizable inputs.
  [Primary paper](https://arxiv.org/abs/0910.4067)

Exact and semantic catalogue and all-state PR searches found no package
for the question's normal-network weighted fit. The recent exact
compatibility test handles required and forbidden partial support in
the near-reticulation-free subclass, with a different feasibility
objective.
[Compatibility PR #1968](https://github.com/vltanh/phylogenetics-open-questions/pull/1968)

The new guarded ladder yields a certified fraction approaching
`(4 sqrt(2) - 3)/3`. The proof is based on a finite slot-count certificate.
The algorithm relabels the template deterministically to cover at least
that certified fraction of any input's total weight, with optional
control of the reticulation count. All labelled candidates are normal by
construction. The finite calculation for 1,000 or 100,000 taxa does not
run relabelling at those sizes. Results describe a worst-case
approximation for the stated weighted objective. Global maximum score,
calibration of biological weights, and statistical reconstruction
accuracy remain outside the claim.

The checks use exact synthetic network switchings and weighted inputs.
No external biological data were used. The manuscript records the
scope of the uncompiled Lean draft.
