# Source audit for ebert2026-constraints.2

- Ebert and Hellmuth Definition 3.2 requires equality inside a strongly
  connected component of the required relation and strict order
  between components. Definitions 4.1 and 5.1 distinguish forbidding
  strict or weak order when both LCAs exist, and forbidding strict
  order while requiring their existence. Section 7 p. 20 asks for
  restricted realization and class-specific closure. Their Theorem
  4.18 is for unrestricted DAGs or phylogenetic networks.
  [Original source](https://arxiv.org/abs/2605.03827v3)
- Aho et al. address required strict LCA comparisons in rooted trees.
  Bodirsky, Jonsson and Van Pham classify rooted binary tree CSPs
  over the branching relation. The new reduction covers equality-only
  required inputs even when candidates are networks with shared ancestry.
  [Strict tree reconstruction](https://doi.org/10.1137/0210030) ·
  [Binary tree CSPs](https://arxiv.org/abs/1503.07310)
- Ebert, Lindeberg and Hellmuth give exact realization results for
  LCA-based ordinary and anchored triple constraints in unrestricted
  network classes. Hellmuth, Lindeberg and Moulton identify normal
  and other network classes encoded by their full LCA relations.
  Complete encoding does not decide arbitrary partial constraints.
  [LCA-based triple consistency](https://arxiv.org/abs/2606.24415) ·
  [Full LCA encoding](https://arxiv.org/abs/2606.16963)
- Schaefer's positive one-in-three problem is the source of the
  realizability and forced-comparison reductions.
  [Primary complexity paper](https://doi.org/10.1145/800133.804350)

The catalogue, all-state exact-ID PR search and semantic PR search
found no duplicate. The general closure worklist and its
complexity in the companion question do not enforce the class
restriction. [Companion PR #1818](https://github.com/vltanh/phylogenetics-open-questions/pull/1818)

For multifurcating rooted trees, the new closure merges root-child
blocks only when required by input rows. The finest closed
partition can be accepted if its children can be built recursively.
All three forbidden modes and the separate strict-required
convention are supported because pair LCAs exist in every tree.
Negative comparison probes give the full forced relation.

On binary networks, equality constraints at an anchor LCA force
two exclusive child groups. The anchored clause gadget yields
NP-completeness for binary trees, normal networks, level-one
networks and galled trees. A selector gives coNP-completeness
for forced weak and strict comparisons even when a binary
realization exists. Both reductions use the source's ordinary
required semantics, with empty forbidden relation. Class-wide
realizability and closure for the broader multifurcating normal,
level-one and galled classes, and binary hardness under strict
required comparisons alone, remain open here.

The checks are exact and synthetic. No external biological data,
independent mathematical review or compiled proof are claimed.
