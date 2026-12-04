# A nonrecursive threshold criterion for tree-realizable LCA relations

This draft answers the rooted-tree specialization of [lindeberg2026.2](../../../questions/lindeberg2026.2.json). It decides arbitrary raw strict/equal LCA relations with explicit incomparable pairs, and constructs a minimum-height realizing tree by one threshold saturation. The result allows multifurcations. At a specified height bound the solver gives a greatest feasible ultrametric.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

Input consists of string `leaves`, optional raw comparisons `R`, optional incomparable comparisons `S`, and optional unoriented `comparable` pairs. Each comparison is a pair of labels, and each label contains one or two leaf names. The tree output is its list of ranked descendant-leaf clusters. Pass `--height H` to use a particular rank bound. The default emits the minimum-height witness.

```bash
python code/solve.py examples/mixed-tuple.json
python code/solve.py examples/overlap-impossible-in-a-tree.json
python checks/verify.py
```

Anna Lindeberg, Anton Alfonsson, Vincent Moulton, Guillaume E. Scholz and Marc Hellmuth posed the question. The-Anh Vu-Le directed the work with OpenAI Codex assistance. Six draft Lean proofs are unfinished. Lean and Comparator were deferred.
