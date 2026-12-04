# Full quintet ideals for the remaining five-cycle roots

Draft partial answer to [cummings2026.3](../../../questions/cummings2026.3.json). The six five-cycle cases whose ideals were uncertified in the source now have full affine generators. One explicit hypersurface per case also distinguishes that root generically from all eight rival roots in the source. Other network classes and stochastic image inequalities remain open here.

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Prior-work and verification record](docs/RESEARCH.md)
- [Generators](src/ideals.py) and [symbolic checks](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone Palomar archive](SUBMISSION.md)

With the versions in `checks/requirements.txt` installed, run `python -B checks/verify.py`. To retrieve the complete generator set from Python, put `src` on the import path, import `full_generators` from `ideals`, and call `full_generators(j)` with an archive index in \(\{0,3,4,5,7,8\}\). Upstream map and graph data are pinned and MIT-licensed. Lean and Comparator compilation are deferred.
