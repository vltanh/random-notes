# Source and scope

The September 20, 2026 STELAR-X preprint asks in the Discussion, p. 10,
lines 502–506, to accept unrooted gene trees directly. Methods, pp. 10–11,
Eqs. (1)–(2), define the actual objective through rooted gene triplets.
Changing the root of one input gene tree can change that objective
without changing the observed unrooted tree. The native documentation's
`process_unrooted.sh` assigns a clustered-outgroup root to each gene
before inference. The proposed adapter changes the observables and
retains the rooted species-tree output.
[STELAR-X journal paper](https://doi.org/10.1101/gr.282257.126)
[September preprint](https://doi.org/10.1101/2025.11.22.689894)
[Native input documentation](https://github.com/aaniksahaa/STELAR-X#input-requirements)

Exact stable-ID and semantic searches of open, closed and merged PRs
found no prior answer for this question. The nearby polytomy question
`stelar-x.4` concerns the original rooted input objective.
Prior methods differ in their observables and outputs.

- Allman, Degnan and Rhodes, Proposition 3 and Theorem 9, identify the
  unrooted species metric tree from the four-leaf law and the rooted
  metric species topology from unrooted laws with at least five taxa.
  They assume one lineage per taxon under the MSC. Lemma 5 shows that
  restricting gene-tree topologies gives the distribution on the
  corresponding induced species subtree.
  [Primary paper](https://doi.org/10.1007/s00285-010-0355-7)
- Tabatabaee, Roch and Warnow, QR-STAR §2.3, Theorems 1–2 and Lemma 7,
  give consistent local quintet fitting and rooting on a specified
  unrooted backbone using a fixed linear encoding. The panel has at
  most $2n-3$ quintets and the preprocessing time is $O(nk)$ when $k$
  gene trees are available. Their local fitter can supply the adaptive
  oracle in this package. The manuscript uses a separate finite-grid
  fitter and proves a bound along the fixed true adaptive trajectory.
  [Conference paper](https://doi.org/10.1007/978-3-031-29119-7_3)
  [Extended journal paper](https://doi.org/10.1089/cmb.2023.0185)
- Wu, Kao, Lin and You, Theorem 2, give quartet insertion with
  logarithmically many ideal quartet queries per taxon. This supplies
  the unrooted backbone stage. The package conditions on its exact
  query trajectory to handle shared loci.
  [Primary paper](https://doi.org/10.1186/1748-7188-3-1)
- ASTRAL-X, Methods, Eq. (1), preserves quartet-based species tree
  inference from unrooted gene trees at scale. Its unrooted output
  could serve as backbone input. Zaman et al. measure the effects of
  rooting or root choice before STELAR rather than replacing its
  rooted objective.
  [ASTRAL-X preprint](https://doi.org/10.64898/2026.07.31.742122)
  [STELAR rooting comparison](https://doi.org/10.1371/journal.pcbi.1014782)

The adaptive upper and nonadaptive lower bounds compare rooted
quintet topology answers on a known binary backbone. Returning full
local metric information or querying arbitrary sites could change the
query model. The sample bound allows shared loci across queries and
taxon masks jointly independent of the gene genealogies. Estimated
gene-tree errors, topology-dependent missingness, native CPU/GPU
integration and throughput are outside the proved scope.
