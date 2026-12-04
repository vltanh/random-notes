# Exactly when LCA closure representatives form matroids

This draft answers [lindeberg2026.9](../../../questions/lindeberg2026.9.json). A fixed DAG has the matroid property for every LCA relation that it realizes precisely when no two distinct two-leaf labels with defined LCAs have comparable LCAs. Equal LCAs count as comparable. The positive case gives partition matroids and an arbitrarily large network class with all pair LCAs defined. Every rooted tree with at least three leaves has a counterexample.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

The standard-library reference classifier reads a JSON object with string vertex labels and parent-to-child arcs. In the negative case it emits a ground relation and two inclusion-minimal representatives certifying failure of the matroid axioms.

```bash
python code/classify.py examples/positive-pair-clusters.json
python code/classify.py examples/resolved-triple.json
python checks/verify.py
```

Anna Lindeberg, Anton Alfonsson, Vincent Moulton, Guillaume E. Scholz and Marc Hellmuth posed the question. The-Anh Vu-Le directed the work with OpenAI Codex assistance. Six draft Lean proofs remain unfinished. Lean and Comparator were deferred.
