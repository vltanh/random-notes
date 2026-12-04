# An exact star Fréchet test and stickiness in tropical tree space

This draft gives a statistical specialization of [monod2026.2](../../../questions/monod2026.2.json). On rooted equidistant tree space under the ordinary squared tropical distance, one maximum flow tests whether the unresolved star is a finite-sample mean. When it is a mean, a polynomial pair closure tests exact uniqueness. For any nontrivial label-exchangeable ultrametric law with finite second moment, the star is the unique population mean and eventually the unique empirical mean almost surely.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

The standard-library reference accepts a JSON leaf count of at least three and a list of ultrametric vectors in lexicographic pair order. Entries and weights can be integers or rational strings. The result gives an exact decision and a descending partition if the star loses. With `--unique`, an optimal star is checked for uniqueness and a flat partition is reported if it exists.

```bash
python code/solve.py examples/three-cherries.json --unique
python code/solve.py examples/flat-partition.json --unique
python checks/verify.py
```

Anthea Monod, Bo Lin, Ruriko Yoshida and Qiwen Kang posed the question. The-Anh Vu-Le directed the work with OpenAI Codex assistance. Seven Lean proofs remain unfinished. Lean and Comparator were deferred.
