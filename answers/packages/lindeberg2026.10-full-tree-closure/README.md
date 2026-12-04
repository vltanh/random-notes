# Smallest generators of the full LCA order of a rooted tree

This draft answers the rooted-tree case of [lindeberg2026.10](../../../questions/lindeberg2026.10.json). For a tree with at least three leaves, a smallest subset preserving the full classical LCA closure has one comparison per leaf pair except each cherry. The optimum is 0 at one leaf and 1 at two leaves. The construction works for multifurcations and respects the original raw interpretation of equality and strict ancestry.

A separate exact example gives the optimum for a reticulate family where the number of pairs with large LCA clusters does not capture the cost of keeping small pairs supported.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

The standard-library reference accepts a rooted tree encoded by nested arrays of child subtrees and string leaf labels. It also accepts an explicit full order in an object with `leaves` and `full_order` keys. A label in an ordered comparison is a list of either one or two distinct leaf names. The order input assumes the supplied relation is a full tree LCA order, including singleton comparisons. The program prints a minimum subset as ordered comparisons.

```bash
python code/solve.py examples/cherry-polytomy.json
python checks/verify.py
```

Anna Lindeberg, Anton Alfonsson, Vincent Moulton, Guillaume E. Scholz and Marc Hellmuth posed the question. The-Anh Vu-Le directed the work with OpenAI Codex assistance. Six draft Lean proofs are unfinished. Lean and Comparator were deferred.
