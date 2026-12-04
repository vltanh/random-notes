# Verification

`python checks/verify.py` emits [results.json](checks/results.json).
It checks 1,200 indexed joins, including frequency-product order,
and 1,459 incremental batches against independent full rebuilds.
It also exercises four quadratic-output instances, the six-taxon
nonimplication and an all-incomplete ten-taxon fixture. Exact
quartet agreement rises from 216 for the stipulated seed to the
attainable ceiling of 260 on the fixture's 212 loci.

The optional native replay uses the published ASTRAL-X v1.1.0 Linux
archive whose SHA-256 is recorded in
[native-results.json](checks/native-results.json).

```sh
python checks/verify.py --native-astralx /path/to/astralx --scratch /path/to/scratch
```

The release's S1 saved species tree has score 168 by both direct
quartet enumeration and fixed-tree scoring with I1 through I4.
The inference summary on that run prints 132. The external expansion
from its saved tree has a directly enumerated score of 245.
Disabling anchor-outgroup reduction in this release triggers a
traceback failure on the same fixture. These are release-specific
observations. The comparison uses the score of the saved topology.

The TeX draft was rendered with Tectonic. Standalone archive replay,
schema, immutable dependency pins and source statement alignment
passed. Nine Solution proofs are unfinished. Lean elaboration,
Comparator and axiom auditing are deferred.
