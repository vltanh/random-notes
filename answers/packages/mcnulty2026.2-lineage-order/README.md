# Adding one lineage to a balanced species subtree

This is a partial answer to [mcnulty2026.2](../../../questions/mcnulty2026.2.json). McNulty asks whether every adjacent step toward an even split increases the two-forest lineage count stochastically under a common Kingman branch length.

- The mean and the highest tail strictly increase at every adjacent step for all positive finite branch lengths.
- A bound on the tagged lineage's path exposure gives complete stochastic ordering for sufficiently unbalanced splits and proves additional individual tails.
- Exact rational polynomial certificates give the complete order through 25 leaves for every common branch length. Together with the exposure bound, they give the complete order for any $k$ when the smaller side starts at one, two or three leaves.
- An exact counterexample rules out pointwise ordering of conditional tag survival. The convolution inequality for unrestricted intermediate tails remains open.

The [draft paper](docs/paper.pdf), [TeX source](docs/paper.tex), [research note](RESEARCH_NOTE.md) and [verification](VERIFICATION.md) document the result and its limits. The [standalone Palomar source](palomar-source.zip) includes eleven unfinished Lean targets and exact dependency pins. Lean and Comparator execution are deferred.

Run the complete exact check with Python 3.10 or later using the standard library. Omit the size option for a quick run through 17 leaves.

```bash
python checks/verify.py --maximum-leaves 25
sha256sum -c palomar-source.sha256
```

Zachary McNulty formulated the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance.
