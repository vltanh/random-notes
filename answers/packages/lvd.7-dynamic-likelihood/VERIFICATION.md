# Verification

Run `python checks/verify.py` at the package root. The verifier compares the rooted cache against an independent Felsenstein traversal after accepted topology changes, transitions and observations. It checks some program states while a rooted SPR has temporarily separated the forest. Forty cases additionally use exhaustive state assignments. Two-state to four-state synthetic models have rational parameters, zero entries, missing observations and nonuniform root priors.

All 1,824 pruning comparisons agree. The updates include 288 NNIs, 288 SPRs with 242 topology changes, 288 transition replacements, 288 ordinary unary changes and 48 explicit zero-observation tests. The top-tree table join is separately compared with 252 exact direct contractions of path clusters. [Recorded results](checks/results.json)

The structural tests use a fixed batch of 96 accepted NNIs at each initial tree size. They count matrix products and node refreshes from the cache and changed parent-to-root path lengths from the represented tree. The numbers describe structural work. Exact arithmetic, alphabet size and implementation affect running time. `python examples/nni.py` shows how to score one accepted NNI using the public API.

The manuscript PDF was rendered from its checked-in TeX. The standalone archive includes the exact reference code, tests, proof draft and immutable Lean dependency pins. Eleven targets cover the table join, conditional ownership, matrix semantics and work bound. All remain `sorry`. Lean and Comparator were deferred as requested.
