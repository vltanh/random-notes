# Verification

Run `python checks/verify.py` from the package root. The verifier enumerates every possible supported pair and anchored cluster table through four leaves and independently filters for closure. It groups the resulting 3,742 feasible tables by the exact sparse relation. There are 2,147 sparse fibres, of which 1,666 have unique cluster families and 481 do not. In 1,348 of the unique cases some pair remains undefined.

The test reconstructs 2,147 Hasse DAGs, validates 3,015 explicit witnesses by direct reachability and LCA extraction, and checks all 64 possible three-leaf sparse relations for consistency. On 700 independently generated DAGs it checks the least table and provides 1,349 exact rooted realizations of tested tables. The examples isolate a unique undefined pair and an ambiguity with unchanged support. [Recorded results](checks/results.json)

The manuscript PDF was rendered from its checked-in TeX. The standalone archive includes the Python implementation, exact verification, examples, and Lean draft with immutable dependencies. The eleven Lean targets encode the table conditions, least-closure and single-deviation identities, and the exact uniqueness criterion for matching tables. The correspondence with DAG realizations is proved in the manuscript. All eleven proof bodies remain `sorry`. Lean and Comparator were deferred as requested.
