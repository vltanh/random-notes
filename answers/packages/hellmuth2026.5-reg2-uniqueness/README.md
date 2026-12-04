# When sparse LCA comparisons determine the 2-regularization

This draft answers [hellmuth2026.5](../../../questions/hellmuth2026.5.json). The input is the complete triple-like relation and its leaf set. The algorithm decides whether all DAGs with exactly those observations have the same 2-regularization. It reconstructs the unique regularization or gives two explicit DAGs with different regularizations.

There are two possible obstructions. A pair absent from the observations may be able to acquire a unique LCA. A cluster already forced by the observations may be able to expand. One optional pair or one added leaf followed by closure suffices to witness any failure of uniqueness. The criterion applies when some pairwise LCAs are undefined.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary-source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

Use Python 3.10 or later with the standard library.

```bash
python code/identify.py examples/unique-undefined.json
python code/identify.py examples/ambiguous-membership.json
python checks/verify.py
```

The JSON input lists the leaves and every observed ordered comparison between two distinct pairs sharing one leaf. An omitted comparison is absent from the exact relation. A unique answer returns cluster labels, the transitive-reduction edges of the regularization, and one DAG that realizes the sparse relation. An ambiguous answer also supplies an alternative regularization and a second realizing DAG. A forced but unlisted comparison certifies inconsistent input.

Marc Hellmuth, Anna Lindeberg and Vincent Moulton posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. The eleven Lean targets remain unfinished, and Lean and Comparator were deferred.
