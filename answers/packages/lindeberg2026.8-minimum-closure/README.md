# Minimum closure representatives of LCA constraints are NP-complete

This draft answers [lindeberg2026.8](../../../questions/lindeberg2026.8.json). Finding a smallest closure-preserving subset of a realizable relation is NP-hard. The decision version is NP-complete even when all distinct input pair labels share one leaf and their constraints are realized by a supplied rooted binary caterpillar.

For the common-anchor subclass, the full closure is equivalent to directed reachability, including its singleton comparisons. The optimum is the Minimum Equivalent Digraph optimum. It can be computed by the transitive reduction of the condensation and an exact search within each nontrivial strongly connected component. This gives a polynomial algorithm on acyclic inputs and a fixed-parameter algorithm in the largest component size.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Research note](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

Run the Python 3.10 reference implementation using the standard library.

```bash
python code/solve.py examples/three-leaf-spokes.json --maximum-scc 3
python checks/verify.py
```

The solver accepts abstract non-anchor leaf labels and loop-free arcs between them. Each arc represents a comparison of two pairs sharing the anchor leaf. It reports a minimum input subrelation and the resulting closure size. The optional component limit bounds the exhaustive search used within an SCC. The hardness proof concerns the source's arbitrary realizable relations, with equality constraints allowed within cycles.

Anna Lindeberg, Anton Alfonsson, Vincent Moulton, Guillaume E. Scholz and Marc Hellmuth posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. Nine Lean proof targets remain unfinished, and Lean and Comparator were deferred.
