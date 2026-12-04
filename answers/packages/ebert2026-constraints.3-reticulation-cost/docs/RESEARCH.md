# Source audit for ebert2026-constraints.3

- Ebert and Hellmuth §7 p. 20 ask how combinatorial properties of
  required and forbidden LCA comparisons constrain the structure of
  their realizations. Under Definitions 3.2, 4.1 and 5.1, the native
  reflexive rows ensure unique LCAs and the same-layer singleton
  prohibitions express the same exclusions in all three forbidden modes.
  [Original source](https://arxiv.org/abs/2605.03827v3)
- Jansson and Sung define reconstruction at level one in terms of the
  rooted triplets a network displays topologically. Murakami et al. use
  binary blob levels and the tree-child path property. The present cost
  constraints concern hardwired LCAs, not displayed trees.
  [Level-one reconstruction](https://doi.org/10.1016/j.tcs.2006.06.022) ·
  [Level and tree paths](https://doi.org/10.1007/s11538-019-00641-w)
- Hellmuth, Lindeberg and Moulton recover networks in several classes
  from full LCA relations. Their encoding setting supplies information
  beyond the partial ordinal comparisons. The finite check uses the
  normal isolation rule of Bordewich et al. Lemma 3.2.
  [Full LCA relation encoding](https://arxiv.org/abs/2606.16963) ·
  [Normal isolation rule](https://doi.org/10.1007/s00285-018-1218-x)

The catalogue and all-state PR searches found no earlier package for
this structural cost. The companion restricted-realization package
classifies decision and forced-comparison complexity for binary classes,
with a constructive criterion for multifurcating rooted trees.
[Companion PR #1980](https://github.com/vltanh/phylogenetics-open-questions/pull/1980)

The ordinal family fixes a shared focal leaf and requires all markers
in a layer to be incomparable, with complete strict comparisons between
layers. For widths `w_i`, the minimum binary reticulation count is
the sum of `w_i-1`, the minimum level is their maximum, and in
binary tree-child or normal networks the extra leaf requirement is
the sum of the positive parts of `w_i-2`. The simultaneous minima
are attained by a layered construction. The nonbinary normal variant
attains the minimum number of reticulate vertices and the minimum
indegree excess without extra leaves.

The bounds apply when these layer comparisons can already be deduced
from broader observations. Exact attainment assumes only the native
layer constraints and unconstrained extra labels. Other partial orders,
interactions between distinct focal leaves, and general structural
optimization remain open here. All computational tests are synthetic.
