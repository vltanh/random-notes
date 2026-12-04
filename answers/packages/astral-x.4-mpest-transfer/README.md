# Compact fixed-topology MP-EST from rooted-triplet profiles

A partial answer to `astral-x.4`. This transfers compact tree
preprocessing and independent score aggregation to a separate
coalescent summary method. The MP-EST objective and its edge
gradient require no per-triplet table. Virtual gene trees and
bit-packed range indexes give quasi-linear time for balanced
species trees, including incomplete gene trees.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Reference evaluator and fitter](code/likelihood.py) and [checks](checks/verify.py).
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md).
- [Standalone Palomar archive](palomar-source.zip) and [checksum](palomar-source.sha256).

Supply one rooted binary species tree and semicolon-separated
rooted binary gene trees with at most one leaf per species per
locus. Internal species branch lengths are read in coalescent
units. The output provides the MP-EST log pseudolikelihood
kernel and a gradient indexed by preorder node numbers. With
`--fit`, the program either identifies an increasing ray or
returns a finite fit and its evaluated objective-gap bound.
It omits the data-only multinomial coefficient, as in MP-EST v3.

```sh
python code/likelihood.py genes.nwk --species species.nwk --method indexed
python code/likelihood.py genes.nwk --species species.nwk --method indexed --fit
python checks/verify.py
sha256sum -c palomar-source.sha256
```

The scorer streams ancestor-pair counts. The fitter caches them
across parameter updates. This is a fixed-topology redesign.
Native topology search and genome-scale benchmarking remain open.

Anik Saha and Md. Shamsuzzoha Bayzid posed the redesign question.
Liang Liu, Lili Yu and Scott V. Edwards developed MP-EST.
The-Anh Vu-Le directed the work. OpenAI Codex helped develop the
proofs and drafted the manuscript, program, checks and Lean targets.
