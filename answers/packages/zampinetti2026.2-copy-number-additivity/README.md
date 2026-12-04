# Additivity of breakpoint and likelihood distances for copy-number trees

Draft answer to `zampinetti2026.2`. Appendix A.1 asks whether the model-corrected distances are additive on the true copy-number tree. [Zampinetti et al., Appendix A.1, p. 30](https://doi.org/10.64898/2026.07.30.739152).

A permitted four-leaf event history violates the four-point condition for the in-house benchmark's corrected leaf-to-LCA leg sums. A five-leaf example violates it after correcting the population breakpoint proportions at the benchmark parameters. The latter conclusion is certified by bounded integer uniformization. An analytic expansion gives a second regime for all sufficiently small event rates.

For correctly specified SCONCE2 pair laws with common known rates, an eigenfunction moment identifies each of the three times from the population transition. Known negative-binomial emissions with distinct state means also suffice using the two-window read-count law. The resulting path-time distances are additive under a common true time tree. Finite-data estimates and CNAsim model misspecification remain open. [Hui and Nielsen, pp. 13–16, Eqs. (2)–(10)](https://doi.org/10.1186/s12859-022-04890-w).

- [Manuscript](docs/paper.pdf), [TeX source](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Population certificate](checks/population.py) and [finite and exact moment fixtures](checks/verify.py).
- [Lean definitions](lean/CnAdditivity/Defs.lean), [theorem targets](lean/CnAdditivity/Main.lean), and [standalone Palomar source](submission/palomar-submission.tar.gz) with [SHA-256](submission/SHA256SUMS).

```sh
python3 checks/verify.py
python3 -m pip install -r checks/requirements.txt
python3 checks/population.py
```

The finite and moment fixtures use only the Python standard library. The population certificate uses Python 3.14.10 and NumPy 2.4.4. The optional native replay and its pinned revision are documented in the source audit.

Lean 4 is pinned to `v4.37.0-rc1` and mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All eight theorem targets have unfinished proofs. Lean and Comparator runs are deferred.

Vittorio Zampinetti, Harald Melin, Alva Hallin and Jens Lagergren posed the question. Sandra Hui and Rasmus Nielsen developed SCONCE2. The-Anh Vu-Le directed this research. OpenAI Codex (GPT-6.2) assisted with the source audit, proofs, interval certificate, tests and Lean draft. Apache-2.0.
