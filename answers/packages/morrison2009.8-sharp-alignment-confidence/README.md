# Sharp alignment confidence from a common posterior summary

This draft gives a partial answer to `morrison2009.8`, David A. Morrison's question about whole-alignment and positional quality in [A framework for phylogenetic sequence alignment](https://doi.org/10.1007/s00606-008-0072-5), pp. 144–145 and Fig. 10.

For independently derived alignments of the same sequences, a common reference distribution gives a gap-aware partner-agreement score and its exact positional decomposition. Pairwise marginals determine this score. They can leave exact-column confidence and candidate rankings ambiguous. A sparse linear program gives sharp ranges under a shared set of pairwise and arc constraints, with attaining posterior laws supplied by decomposing the extremal flows. For fixed arc marginals, a scan gives the excess-flow and bottleneck endpoints for an anchored block. Universal agreement on conservation and downstream phylogenetic suitability remains open.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Aligned FASTA evaluator](checks/quality.py), [marginal bounds](checks/bounds.py), and [verification](checks/verify.py)
- [Lean declarations](lean/palomar/AlignmentConfidence/Solution.lean) and [standalone source archive](submission/palomar-submission.tar.gz)

## Use

From the package directory, run the evaluator with independently generated candidate and common reference alignments in aligned FASTA.

```sh
python3 checks/quality.py candidate.fa reference-1.fa reference-2.fa --weights 2 1
python3 checks/verify.py
```

References and candidate must contain the same named ungapped sequences. The evaluator uses exact rational weights and labels columns by ungapped residue coordinates. In the JSON output, `partner_agreement` is the expected fraction of just those partner assertions that agree. Its whole-alignment value is the column mean weighted by the number of assertions, including asserted gaps. `exact_column` is the full-column occurrence probability. `mean_exact_column` averages the exact probabilities by candidate column.

The optional marginal solver and exhaustive-path comparison were checked with SciPy 1.18.1. The standard-library scorer and default verification need Python 3.10 or later. Use an environment with the pinned SciPy to run the optional solver.

```sh
python3 checks/verify.py --lp
PYTHONPATH=checks python3 - <<'PY'
from fractions import Fraction as F
from bounds import solve_columns

pair_marginals = {(0, 0, 1, 0): F(1, 3), (0, 0, 2, 0): F(1, 3), (1, 0, 2, 0): F(1, 3)}
lower, upper = solve_columns((1, 1, 1), pair_marginals, {(0, 0, 0): 1})
print(lower.value, upper.value)  # 0 1/3
PY
```

The solver uses zero-based rows and residue coordinates. Its current implementation enumerates the full grid, which is suitable for small numbers of short sequences. It checks exact rational primal and dual certificates before returning a value. An LP solver can report infeasibility for inconsistent input or fail to yield a rational certificate on a numerically difficult case.

## Formalization

Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Five theorem bodies are unfinished. The declarations cover positional grouping, the three-residue calculation, flow representation, the additive arc identity and the sharp anchored interval. Lean compilation and Comparator execution are deferred.

```sh
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The-Anh Vu-Le directed the research, with OpenAI Codex assistance. The paper credits Schwartz, Myers and Pachter for alignment metric accuracy, Herman and coauthors for the alignment DAG representation, and Khan and coauthors for the excess-flow lower bound.
