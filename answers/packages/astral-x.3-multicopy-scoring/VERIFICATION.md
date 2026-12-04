# Verification

`python checks/verify.py` reproduces [results.json](checks/results.json).
It compares sparse intersection counts with explicit species sets
in 6,648 cases, and the compiled score with direct enumeration of
resolved anchor-equivalence classes in 3,615 species-tree comparisons.
It also checks 240 full-search optima, 240 restricted-search optima,
one complete-locus seeding case and rejection of an invalid tag.

Two additional synthetic gene families were rooted and tagged by
ASTER at commit `ddc3dc6b28b20cecfec18cede8c6247decc82b77`. The
reference adapter reads the resulting Newick, applies the same
gene-to-species mapping, and agrees with direct enumeration.
To replay, pass `--native-aster /path/to/astral-pro --scratch /path/to/scratch`.
[ASTER source](https://github.com/chaoszhang/ASTER/tree/ddc3dc6b28b20cecfec18cede8c6247decc82b77)

The TeX draft was rendered and the exact tests were replayed from
the deterministic archive. The Palomar schema, dependency pins
and statement texts were checked as source. Nine Solution proofs
are unfinished. Lean elaboration, Comparator and axiom auditing
remain deferred.
