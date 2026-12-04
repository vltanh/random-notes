# Restricted LCA-constraint realization

This package gives a partial answer to `ebert2026-constraints.2`.
The exact solver recognizes and constructs rooted trees allowing
multifurcations, for all three source forbidden modes. The paper
proves NP-completeness of binary restricted realization and
coNP-completeness of forced pair comparisons even for realizable
equality-only inputs.

The proof is in [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
The [source audit](docs/RESEARCH.md) records scope and related work.
The executable code uses the Python standard library.

```sh
python checks/verify.py
python src/restricted_realization.py checks/example.json
python checks/build_submission.py
```

The JSON input gives `taxa` and optional lists `required` and
`forbidden`. Each row has two leaf pairs, each encoded as two
integer entries from 0 through `taxa-1`. Equal entries form a
singleton. The `forbidden_mode` field accepts `strict`,
`strict-lca` or `weak`. The two strict modes coincide on trees.
Required arcs within a strongly connected component require
equality. Other required arcs impose strict order. The optional
`--only-strict-required` flag imposes strict order on every required arc.

The output is an adjacency map with internal vertices labelled by
negative integers. The module also exposes exact tree closure
queries and the two binary hardness reductions. Four draft Lean
proofs remain unfinished. Lean and Comparator compilation were
deferred.
