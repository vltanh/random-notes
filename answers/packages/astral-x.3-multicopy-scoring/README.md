# Compact tagged multicopy quartet scoring for ASTRAL-X

A partial answer to `astral-x.3`. Sparse, signed least-common-ancestor
events evaluate the exact ASTRAL-Pro score in two tree passes per
candidate tripartition. Speciation tags make the eligible exterior
updates disjoint. The original species-cluster dynamic program can
use these weights with its existing transition constraints.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Reference optimizer](code/infer.py) and [independent checks](checks/verify.py).
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md).
- [Standalone Palomar archive](palomar-source.zip) and [checksum](palomar-source.sha256).

Use fixed rooted binary gene families. Mark duplication nodes with
an internal Newick label `D` and leave speciation nodes unlabeled or
label them `S`. The program rejects speciation tags whose child species
sets overlap. Put species names directly on the leaves or give a
tab-separated gene-name to species-name mapping. Optional branch
lengths are accepted and discarded. Supply a JSON array of admissible
species clusters, seed candidates from complete single-copy families,
or combine the two.

```sh
python code/infer.py tagged.nwk --mapping taxon-map.tsv --clusters clusters.json
python code/infer.py tagged.nwk --seed-complete
python checks/verify.py
sha256sum -c palomar-source.sha256
```

The reference adapter works with ASTER's tag-only output. Its
exactness is conditional on the supplied tags and species cluster
family. The adapter runs separately from native ASTRAL-X. The
multicopy CUDA implementation and genome-scale performance remain
open.

Anik Saha and Md. Shamsuzzoha Bayzid posed the question. Chao Zhang
and colleagues developed ASTRAL-Pro. The-Anh Vu-Le directed this
work. OpenAI Codex helped develop the proofs and drafted the
manuscript, code, checks and Lean targets.
