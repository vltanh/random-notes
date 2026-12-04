# Source and scope for francis2026.4

- Francis and Semple §7 p. 18 ask for a more practical test using
  incomplete rooted triples. This package interprets it as the
  existence of a network on the same labels which displays the listed
  triples, with optional explicitly forbidden rows. Their Theorem
  1.3 gives injectivity from exact complete support within the class.
  [Version of record](https://doi.org/10.1007/s00285-026-02483-2)
- Jansson and Sung give a polynomial dense-input algorithm for
  galled networks. Jansson, Nguyen and Sung Lemmas 16–18 and Theorem
  7 give a nondense hardness reduction. Their positive instance has
  a normal single gall because both merge arms have a pendant leaf
  and their other internal vertices are tree vertices. Every network
  with one reticulation is galled, so the negative argument applies
  with the one-reticulation cap. The reduction does not handle
  unrestricted reticulation count in our class.
  [Dense algorithm](https://doi.org/10.1016/j.tcs.2006.06.022) ·
  [Hardness source](https://doi.org/10.1137/S0097539704446529)
- LEV1ATHAN is a practical algorithm for level-one networks, with a
  guarantee to find a compatible network on dense realizable input.
  TripNet uses height-function estimation and heuristic network recovery.
  [LEV1ATHAN](https://arxiv.org/abs/0910.4067) ·
  [TripNet](https://doi.org/10.1371/journal.pone.0106531)

The all-state and catalogue searches found adjacent results on
recognizing complete triple tables and on sampled display information.
Those require complete supports as inputs or recover them via a
sampling assumption. The present inputs can have deterministically
missing values and are used directly.
[Complete image PR #1956](https://github.com/vltanh/phylogenetics-open-questions/pull/1956) ·
[Sampled display PR #1436](https://github.com/vltanh/phylogenetics-open-questions/pull/1436)

The master problem chooses a topologically ordered graph and three
nonreconverging paths per required triple. Each returned normality or
negative-observation failure contributes an arc-set exclusion valid
for every feasible realization. Exactness is finite and does not
rely on random sampling. Suppressing unary vertices in the forest
after deleting reticulation arcs bounds the search by
`floor((n-1)/2)` reticulations, with equality for ladders. When
recording missing status as unknown, even the full support from a
tree fails to identify its topology within the larger network class.
A flipped unknown row can witness ambiguity precisely because the
original theorem gives injectivity for exact full supports.

Checks compare 99 partial signed inputs to exact three- and four-taxon
switching catalogues, test the bound on eight ladders, and give four
additional sparse solver fixtures. A nondense five-taxon positive-only
fixture requires two reticulations. The complete seven-leaf ladder
fixture could exceed a configured 3-second limit on an individual
solver call and correctly produced unknown. Worst-case search cost
may be exponential. No biological data and no independent mathematical
review were used.
