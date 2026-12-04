# The STELAR-X design transfer to ASTRAL-X

The Discussion of Saha and Bayzid's *Scaling coalescent-based species
tree inference to 100,000 taxa with STELAR-X* (2026, p. 10 in the
September preprint) proposes moving compact representation, tailored
double hashing, efficient weight aggregation and GPU-accelerated
precomputation to quartet-based ASTRAL. The same authors implement this
transfer in the public ASTRAL-X v1.1.0 release of October 12, 2026.
[STELAR-X](https://doi.org/10.1101/gr.282257.126)
[ASTRAL-X release](https://github.com/aaniksahaa/ASTRAL-X/releases/tag/v1.1.0)

The methods manuscript, *ASTRAL-X: Scaling Coalescent-Based Species
Tree Inference to 300,000 Taxa*, is cited as the September 20, 2026
bioRxiv version. Section 2.1, Eq. (1), retains maximization of shared
unrooted quartets. Its proof of consistency in Theorem 2.4 uses
complete, error-free gene trees under the multispecies coalescent.
The code accepts incomplete input as a separate implementation feature.
[ASTRAL-X preprint](https://doi.org/10.64898/2026.07.31.742122)

| Proposal in STELAR-X | In the released ASTRAL-X implementation |
| --- | --- |
| Compact data representation | Section 2.4, pp. 5–6, represents ordinary taxon clusters as intervals or complemented intervals in the gene leaf-order arrays. It encodes gene tripartitions using two such child regions and the remaining leaves. The release's `Cluster` also stores several disjoint ranges where one interval is insufficient. [Source](https://github.com/aaniksahaa/ASTRAL-X/blob/8db67d6730322b7c84d2cac52fae5e16721716c6/src/astralx/cluster/Cluster.java) |
| Tailored double hashing | Section 2.7, pp. 11–13, explicitly derives the seeded sum-and-XOR cluster signature from STELAR-X. ASTRAL-X uses the signatures for deduplication, hashes all three gene partition sides, and reuses the algebra for hash subtraction in Section 2.8, Algorithm 1. [TaxonHasher](https://github.com/aaniksahaa/ASTRAL-X/blob/8db67d6730322b7c84d2cac52fae5e16721716c6/src/astralx/hash/TaxonHasher.java) [ClusterHash](https://github.com/aaniksahaa/ASTRAL-X/blob/8db67d6730322b7c84d2cac52fae5e16721716c6/src/astralx/cluster/ClusterHash.java) |
| Efficient weight aggregation | Sections 2.7 and 2.10.1, Eqs. (4)–(5), compute the local agreement from nine intersections and sum it over unique gene tripartitions weighted by their observed frequencies. Sections 2.10.4–2.10.7 give four equivalent intersection methods. The postorder variant accumulates each occurrence directly. [PartitionTable](https://github.com/aaniksahaa/ASTRAL-X/blob/8db67d6730322b7c84d2cac52fae5e16721716c6/src/astralx/partition/PartitionTable.java) [WeightTable](https://github.com/aaniksahaa/ASTRAL-X/blob/8db67d6730322b7c84d2cac52fae5e16721716c6/src/astralx/weight/WeightTable.java) |
| GPU-accelerated precomputation | Section 2.10, Theorem 2.5 and Fig. 1 give up-front tripartition weight computation in parallel before the species-tree dynamic program. Section 2.8, Algorithm 1 also gives a GPU path for cross-tree transitions. The release implements both and includes CPU fallback. [GPUWeightCalculator](https://github.com/aaniksahaa/ASTRAL-X/blob/8db67d6730322b7c84d2cac52fae5e16721716c6/src/astralx/gpu/GPUWeightCalculator.java) [GPUDPBuilder](https://github.com/aaniksahaa/ASTRAL-X/blob/8db67d6730322b7c84d2cac52fae5e16721716c6/src/astralx/gpu/GPUDPBuilder.java) |

The authors' synthetic scaling evaluation, Figure 6a, reports ASTRAL-X
at 300,000 taxa with 1,000 true gene trees using 94.25 GB CPU RAM,
3.87 GB GPU VRAM and 11.65 hours. These are measurements of its
tree-local mode in that experiment.
[ASTRAL-X preprint, Fig. 6](https://doi.org/10.64898/2026.07.31.742122)

## Release check

The Linux x86-64 archive SHA-256 is
`0b42bd27ee37a183ac950e87dd21c43ba60d9b370d7f256e8bffa692c20e7169`.
The release tag resolves to source commit
`8db67d6730322b7c84d2cac52fae5e16721716c6`.
The small CPU replay runs the bundled executable on unrooted input
with one incomplete gene. Each search preset S1–S3 and each
intersection method I1–I4 returns the split pair AB and DE and
quartet score 19. Direct counting gives 15 matches from the three
concordant five-taxon trees, three from the fully sampled discordant
tree and one from the incomplete tree. Any different binary topology
loses at least three agreements with the concordant genes and can gain
at most two with the discordant gene, so the optimum is unique.

```bash
# Set astral_release_bin to the extracted release's bin/astralx.
for search in 1 2 3; do
  for method in 1 2 3 4; do
    "$astral_release_bin" -i fixture.nwk --cpu --threads 1 \
      --search-space "S$search" --intersection-method "I$method"
  done
done
```

This replay checks inference and the CPU scoring outputs. CUDA
execution and the large-scale benchmarks were checked through the
source and preprint, respectively. Repository and all-state PR
searches found no existing exact answer for `stelar-x.2`.
PR #1847 concerns fixed-input-tree scoring of a different question.
[Related PR](https://github.com/vltanh/phylogenetics-open-questions/pull/1847)

Anik Saha and Md. Shamsuzzoha Bayzid posed and implemented the design
transfer. The-Anh Vu-Le and OpenAI Codex curated the record and
checked the source evidence.
