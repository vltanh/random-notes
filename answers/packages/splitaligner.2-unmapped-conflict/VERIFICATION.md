# Verification

`python checks/verify.py` reproduces [results.json](checks/results.json).
It compares direct induced-quartet enumeration with the compressed
dynamic program on 110,556 exact cases and checks 14,981 nondecisive
loci. The cases use all labeled binary trees up to six taxa, a
deterministic subset of seven-taxon topologies, one-leaf omissions and
contracted gene trees. It independently verifies the five-taxon
counterexample, and verifies the whole-split criterion against
direct split presence.

Four replays in free support and full scopes with the native executable confirm
that its coverage and unmatched output distinguish the alternative
quartet profiles even when the pooled histogram is unchanged.
[Native replay results](checks/native-results.json) pin the exact source
commit. Pass `--native /path/to/splitalignerfast --scratch /path/to/scratch`
to reproduce this test with a locally built binary. Native validation used
a C++17 build of the pinned source linked to the system OpenSSL.

The TeX draft was rendered with Tectonic. The archive rebuild is
deterministic and the exact checks were replayed from the extracted zip.
The metadata, theorem names, target signatures and dependency pins were
checked as source. Nine Solution proofs remain unfinished. Lean and
Comparator compilation and axiom auditing are deferred.
