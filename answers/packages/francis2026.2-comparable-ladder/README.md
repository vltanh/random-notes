# Pendant extensions of the Figure 8 rooted-triple collision

This package gives a partial answer to `francis2026.2`. Exactly seven pairs
of slots on the two four-leaf cores support the same ordered lists of
independent pendant grafts while preserving the displayed-rooted-triple
collision. Neither arc of the near-stack path is among them.

The proof is in [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
The [source audit](docs/RESEARCH.md) gives the published scope and remaining
question. The checker uses only the Python standard library.

```sh
python checks/verify.py
python checks/verify.py --census 6
python checks/build_submission.py
```

The first check recomputes all single-leaf profiles and exercises longer
attachments and rooted tree grafts. The optional exhaustive census caps
the reticulation count at two. The Lean and Palomar project has immutable
dependency pins and four unfinished proofs. Lean and Comparator compilation
were deferred.
