# Adaptive quintets for rooted inference from unrooted gene trees

A partial answer to `stelar-x.3`. The adapter consumes unrooted gene
trees and infers a rooted species topology without estimating individual
gene roots. It can use a supplied unrooted backbone or reconstruct one
by quartet insertion. On a correct binary backbone, adaptive rooting
uses at most $\lceil\log_2(2n-3)\rceil$ rooted quintet queries. Any fixed
root-identifying panel needs at least $\lceil(n-2)/3\rceil$ quintets.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Reference adapter](code/adapter.py) and [exact checks](checks/verify.py).
- [Prior work and scope](RESEARCH_NOTE.md) and [verification](VERIFICATION.md).
- [Standalone Palomar package](palomar-source.zip) and [checksum](palomar-source.sha256).

With Python 3.10 or newer, supply semicolon-separated binary Newick
gene trees with plain labels. Branch lengths and internal labels are ignored.

```sh
python code/adapter.py genes.tre --grid 1/4,1/2,3/4
python code/adapter.py genes.tre --grid 1/4,1/2,3/4 --backbone species-unrooted.tre
python checks/verify.py
sha256sum -c palomar-source.sha256
```

The example grid illustrates the CLI. The guarantee in the paper assumes
a grid fine enough for the local quintet separation, true independently
sampled MSC gene trees, and adequate genealogically independent taxon
availability on the true query trajectory. Inconsistent empirical
answers may select an excluded branch and cause the CLI to report an
error. The adapter runs separately from native STELAR-X. Native integration,
genome-scale timing and estimated-gene-tree errors remain open.

Anik Saha and Md. Shamsuzzoha Bayzid posed the question. The-Anh Vu-Le
directed the work. OpenAI Codex developed the adaptation and drafted
the proof, reference program, checks and Lean targets.
