# Adaptive anchored assembly for simple level-2 networks

Draft partial answer to [trimounet.3](../../../questions/trimounet.3.json). The assembler covers all four simple rooted binary level-2 generators. It sorts arc-side leaves with $O(n\log n)$ induced marker requests after a small seed is known. It also finds a seed in $O(n^2)$ requests and gives finite-sample conditions for missing and noisy observations. The order on a known side has an exact ambiguity certificate when some comparisons are absent.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Research record](docs/RESEARCH.md)
- [Prototype](src/assembly.py) and [exact synthetic checks](checks/verify.py)
- [Lean draft](lean/README.md) and [source archives](SUBMISSION.md)

Run `python -B checks/verify.py` from this directory. General multi-blob assembly and identifying the small rooted networks directly from loci remain outside the result. Lean and Comparator compilation are deferred.
