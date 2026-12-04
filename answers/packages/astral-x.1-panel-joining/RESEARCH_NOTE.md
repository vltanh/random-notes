# Source and scope

ASTRAL-X, September 20, 2026, Discussion p. 40, asks to expand the
candidate search space while preserving efficiency when gene trees
are incomplete or inaccurate. Methods §§2.6, 2.8–2.10 distinguish
tree-local, cross-tree augmented and expanded modes. The tree-local
mode uses clusters seen in input gene trees and the full complements
of incomplete clusters. Cross-tree and expanded modes use tree
completion or consensus clusters. The proposal here generates full
splits by checking the shared projection of two incomplete inputs and
updates the cluster graph using only new candidates.
[ASTRAL-X](https://doi.org/10.64898/2026.07.31.742122)

- ASTRAL-II and Mai–Mirarab §2 generate broader candidate spaces
  using completed gene trees. Their placements use many other gene
  trees. Here each joined candidate comes from exactly two projected
  sides with an identical overlap signature.
  [ASTRAL-II](https://doi.org/10.1093/bioinformatics/btv234)
  [Mai and Mirarab](https://doi.org/10.1093/bioinformatics/btab875)
- Grünewald, Steel and Swenson §4 study Meacham split closure
  rules that infer partial splits required by compatible input.
  The proposed join is a full split hypothesis and remains optional
  in the score maximization. The six-taxon witness shows that it
  can be absent from a tree that displays both inputs.
  [Split closure paper](https://doi.org/10.1016/j.mbs.2006.11.005)
- Nute et al., Theorems 7–9, give consistency and obstructions for
  other search-space modifications under missing-data models.
  The new sufficient condition allows no individual gene panel to
  contain a whole side of a true split. It uses separate coverage
  for candidate construction and quartet-score identification.
  Their correction concerns Theorem 11, the internode-distance
  result, outside the ASTRAL results used here.
  [Nute et al.](https://doi.org/10.1186/s12864-018-4619-8)
  [Correction](https://doi.org/10.1186/s12864-020-6540-1)

The exact-ID and semantic all-state PR searches found no prior answer
to `astral-x.1`. Nearby #1795 performs local NNI refinement after
species inference. Nearby #1847 checks native score-only mode. The
optional replay here uses that mode to confirm the exact output-tree
score, with an independent enumeration. Native inference on this
fixture prints a different number. This observation is confined to
the tested v1.1.0 release and fixture.
[NNI draft](https://github.com/vltanh/phylogenetics-open-questions/pull/1795)
[Fixed-tree scoring](https://github.com/vltanh/phylogenetics-open-questions/pull/1847)
[Native release](https://github.com/aaniksahaa/ASTRAL-X/releases/tag/v1.1.0)
