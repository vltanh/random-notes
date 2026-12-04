# Certified alternative merges for SDP rounding

Draft answer to [skums2026.5](../../../questions/skums2026.5.json). The beam follows several alternative cherry merges proposed by the published SDP profile or separability scores. An exact cubic scan per retained state bounds every possible child objective. The minimum over discarded branches gives a global interval for unrestricted BME.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Prior work and verification record](docs/RESEARCH.md)
- [Python prototype](src/beam.py) and [exhaustive synthetic checks](checks/verify.py)
- [Native MATLAB ranker](src/native.py) and [bridge](src/sdp_rank.m)
- [Lean draft](lean/README.md) and [standalone archive](SUBMISSION.md)

Run `python -B checks/verify.py` here to reproduce the rational checks. The optional native interface expects the pinned SDPTree source at commit `244a0f75e462332d352587f52be0cd2d3a951bd7`, plus MATLAB, YALMIP and MOSEK configured through `startup.m` or `MATLABPATH`.

```python
from beam import beam_search
from native import matlab_ranker

ranker = matlab_ranker("/path/to/SDPTree/code", "/path/to/disk-backed/scratch")
result = beam_search(distance_matrix, width=5, fanout=3, ranker=ranker)
```

The example assumes `src/` is on Python's import path and `distance_matrix` is a symmetric zero-diagonal matrix. Use rational or decimal strings for exact intended input values. The optional MATLAB solve is used only for ordering. MATLAB, Lean and Comparator execution are deferred.
