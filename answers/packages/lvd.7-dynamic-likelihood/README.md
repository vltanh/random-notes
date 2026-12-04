# Updating conditional phylogenetic likelihoods after topology edits

This draft answers [lvd.7](../../../questions/lvd.7.json). The one- and two-boundary likelihood tables used in LvD can remain cached on a dynamically maintained decomposition. The top-tree implementation bound is worst-case logarithmic in tree size per link, cut or factor edit, with cubic arithmetic in alphabet size per cluster join. A runnable rooted link–cut implementation gives an amortized logarithmic update bound with the same conditional likelihood.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Research note](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

Run the examples with Python 3.10 or later using the standard library.

```bash
python examples/nni.py
python checks/verify.py
```

The reference module handles one pattern at a time. Supply a fixed state alphabet, each vertex's unary factors, and one directed transition matrix per edge. Include the prior in the root's unary factor. `link` attaches a component root to an existing vertex, `cut` detaches its incoming edge, and `likelihood` scores the component of a supplied vertex. A multi-edge move consists of these operations and the transitions for its new edges. The caller supplies the branch matrices. A cut returns the removed parent and matrix so a trial sequence can be inverted. Exact rational arithmetic is provided by standard Python fractions. Scaling, branch optimization and integration with a likelihood engine remain separate engineering work.

David Bryant, Celine Scornavacca and David L. Swofford posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. The eleven Lean targets remain unfinished, and Lean and Comparator were deferred.
