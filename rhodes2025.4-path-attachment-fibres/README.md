# Exact average-distance fibres on a fixed path backbone

**Question: Partial. Scoped results: Claimed.** Source-reviewed Lean drafts are
provided; no Lean compilation, kernel replay, Comparator/NanoDa acceptance,
external Palomar submission, or human peer review is claimed.

This addresses `rhodes2025.4`, the question of characterizing networks that are
indistinguishable from different data types, from [Rhodes et al. (2025)](https://doi.org/10.1016/j.aam.2024.102804).

## Result

For a **known metric caterpillar backbone and known additional taxon**, consider
positive binary mixing DAGs whose sources attach strictly inside backbone
edges. The data are fixed-edge displayed-tree average distances. The model
allows reticulation stacks and does not impose a clock or tree-childness.

If `f_i` is the distance to anchor `i` after subtracting its known pendant
length, define `s_i = (f_(i+1)-f_i)/(t_(i+1)-t_i)`. The observable law has unique
canonical masses

```
p_0 = (1+s_0)/2
p_i = (s_i-s_(i-1))/2    (0<i<n)
p_n = (1-s_(n-1))/2
c   = (f_0+f_n-(t_n-t_0))/2.
```

The manuscript establishes:

- **Complete equivalence coordinates:** two laws give the same average-distance
  profile exactly when their canonical masses and mean off-backbone length `c`
  agree.
- **Exact binary-positive feasibility:** `c>0`, all masses nonnegative, and no
  singleton positive-mass run. Strictly interior source positions avoid
  degree-four anchors and zero-length subdivisions.
- **Minimum attachment sites:** if positive run lengths are `r_1,...,r_b`, then
  `K = sum ceil(r_i/2)`. An explicit weighted path cover attains it; alternating
  positive knots give a matching lower certificate.
- **Minimum reticulations and spectrum:** the least count is `K-1`, and every
  larger count has a positive binary realization with the same average
  distances. A literal ladder realizes the source law; within-gap splitting
  preserves the profile while adding distinct sites.
- **Arbitrarily large required complexity:** uniform positive masses on
  `2r+2` anchors require `r` reticulations within this class.

The general catalogue question remains open. This does not identify arbitrary
network topology, recover an unknown backbone, transfer the result to the
network coalescent or sequence data, or give a calibrated noisy-data estimator.

## Files

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Formal coverage map](COVERAGE.md), with declaration-level model boundaries.
- [Research and prior-work record](RESEARCH.md), including retained parked work.
- [Independent source-review record](research/independent-source-review.md), with review roles and representation boundaries.
- `lean/PathAttachment/`: finite laws, canonical inversion, path covers,
  exact feasibility and minima, graph counting, actual DAG routing, ladder
  construction, and same-profile refinements.
- `lean/palomar/PathAttachment/`: independent Challenge/Solution, Comparator
  configuration, and official v0.4 metadata.
- [Exact decoder](checks/attachment.py) and [independent checks](checks/verify.py).

## Reproduce

From this directory:

```bash
python checks/verify.py
python checks/attachment.py checks/example.json
python lean/scripts/sync_palomar.py --check
python lean/scripts/audit_sources.py
```

The final source audit finds 172 proof declarations and 32 independent target
statements, with zero implementation admissions or custom axioms. These are
source checks; Lean elaboration and kernel verification remain pending.

The exact checks cover 501 nonempty support patterns through eight anchors,
all 141 feasible patterns against exhaustive path covers, 38 literal binary
networks and 304 full parental switchings through eight sites, and 60 distinct
same-profile laws. They run with Python's standard library.

For a future reviewer who chooses to compile, from `lean/`:

```bash
lake build PathAttachment Palomar
lake env lean scripts/Audit.lean
```

Dependencies are pinned to Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with the reference package's locked
transitive dependencies. Only the Challenge has intentional target holes.

## Attribution and prior art

Rhodes et al. already exhibit five-taxon high-level average-distance mimics;
Willson, Xu--Ané, and Francis--Steel establish related positive and negative
results under different structural or metric restrictions. Sullivant (2026)
already proves stacked-reticulation and two-blob equivalences for broad
displayed-tree sequence models; qualitative hidden complexity is prior art.
Repository PR #20 already classifies a fixed star-reticulation parameter
fibre. The model and result differences are detailed in RESEARCH.md. The elementary
absolute-distance transform and degree conservation are credited as standard.
The proposed new contribution is the exact fibre/feasibility/minimum/spectrum
classification for the stated fixed-backbone class. Priority remains subject
to specialist literature review.

Research directed by The-Anh Vu-Le and developed with OpenAI ChatGPT agents.
License: Apache-2.0. Layout follows
`fischer2025-perfect.3-fixing-taxon-extremum`.
