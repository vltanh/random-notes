# Ordinary path counts collide within the orchard class

Draft resolution of [reichling2026.3](../../../questions/reichling2026.3.json). The two explicit networks are semi-binary, stack-free and orchard with the same seven labels. Every corresponding vertex has the same ordinary path vector. The parent of a fixed leaf has distinct indegrees. Independent grafts give at least $2^{\lfloor n/7\rfloor}$ nonisomorphic realizations of one representation for every $n\ge7$.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](docs/RESEARCH.md)
- [Explicit fixtures](src/collision.py) and [exact checker](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone source bundle](SUBMISSION.md)

Run `python -B checks/verify.py` from this directory. The check uses the Python standard library. Four Lean proofs remain unfinished. Lean and Comparator compilation are deferred.
