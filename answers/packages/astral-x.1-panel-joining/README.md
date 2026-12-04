# Expanding ASTRAL-X using overlapping incomplete gene panels

A partial answer to `astral-x.1`. Two panels can supply a full
split candidate when they cover the taxa jointly and the projected
splits agree on both sides of their shared taxa. An overlap index
enumerates only compatible pairs and can rank the proposals within
each panel pair. An incremental exact optimizer reuses unchanged
scores and states when the candidate family grows.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Reference implementation](code/infer.py) and [checks](checks/verify.py).
- [Prior work and scope](RESEARCH_NOTE.md) and [verification](VERIFICATION.md).
- [Standalone Palomar archive](palomar-source.zip) and [checksum](palomar-source.sha256).

Supply binary unrooted Newick gene trees separated by semicolons
and a full seed species tree. A binary display root and ignored
branch lengths are accepted. The reference run starts with the
seed's splits and then adds the joined proposals. The Python API
also accepts an arbitrary saved cluster family.

```sh
python code/infer.py genes.nwk --seed seed.nwk --budget 1000
python checks/verify.py
sha256sum -c palomar-source.sha256
```

The optional budget is per pair of taxon sets. Removing it admits
all two-sided compatible joins. An untruncated search has a
finite-sample recovery guarantee under the paper's independent
true-MSC observations and coverage conditions. Native integration,
large-scale benchmarking and robustness to estimated gene-tree
errors remain open.

Anik Saha and Md. Shamsuzzoha Bayzid posed the question. The-Anh
Vu-Le directed the work. OpenAI Codex helped develop the proofs
and drafted the manuscript, program, checks and Lean targets.
