# Bipartition cover guarantees from partial species trees

This draft answers [mcnulty2026.1](../../../questions/mcnulty2026.1.json). It gives a finite-sample guarantee that a collection of independent MSC gene trees contains every nontrivial species split, even when some clades of the species tree are unresolved.

The algorithm uses three related bounds. A product bound improves the published topology-free union bound. Exact inclusion–exclusion improves the product on small blocks of splits when the topology is resolved. For a partially resolved topology, the program minimizes the product over all binary refinements consistent with the known clades. A six-tip example at 90% confidence needs five loci with the two unresolved root clades specified, versus seven with the published topology-free bound.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar archive](palomar-source.zip) and [checksum](palomar-source.sha256)

Run with Python 3.10 or later using the standard library.

```bash
python code/bound.py examples/six-root-clades.json 5
python code/bound.py examples/six-resolved.json 5 --block-size 3
python checks/verify.py
```

The JSON input is a nested labeled tree. A node with more than two children leaves their binary relationship unspecified. Set `q_upper` to an exact rational upper bound on exp(−t) for every branch in coalescent units. The optional `edge_caps` list specifies stronger bounds for known proper clades, each as a leaf list and its `q_upper`. The result reports rational bounds and a minimizing refinement. The events in these guarantees require completion within a species edge. Other genealogies can display the same split without completing on its witness edge.

Zachary McNulty posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. Eleven proof targets remain unfinished. Lean and Comparator were deferred.
