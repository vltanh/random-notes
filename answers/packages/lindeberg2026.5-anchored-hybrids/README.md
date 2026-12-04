# Exact hybrid minima for anchored LCA clusters

This draft gives exact results for a prescribed-cluster subclass of [lindeberg2026.5](../../../questions/lindeberg2026.5.json). The minimum number of hybrid vertices is the number of distinct nonprincipal leaf-membership sets when the prescribed ancestor order is a forest. For an antichain, the minimum rooted block maximum is the largest number of these sets in a single component of the cluster overlap graph. One network attains both antichain objectives.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

The standard-library program accepts a JSON object with a `parents` mapping from each cluster to its immediate parent or `null`, and a `leaf_rows` mapping from each input leaf to its complete upward-closed set of desired clusters. It outputs the private-anchor leaves, original-style LCA relation, a realizing network, and the exact objectives covered by the theorem. An absent block optimum is shown as `null`.

```bash
python code/solve.py examples/intersecting-components.json
python code/solve.py examples/ancestor-forest.json
python checks/verify.py
```

Anna Lindeberg, Anton Alfonsson, Vincent Moulton, Guillaume E. Scholz and Marc Hellmuth posed the question. The-Anh Vu-Le directed the work with OpenAI Codex assistance. Six draft Lean proofs remain unfinished. Lean and Comparator were deferred.
