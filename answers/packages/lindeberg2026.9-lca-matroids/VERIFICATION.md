# Verification

The checker independently obtains LCAs as minimal common ancestors of the relevant leaves and constructs the full weak LCA order. It saturates candidate relations using the paper's support, transitivity and cross-consistency rules. For each selected ground relation it enumerates minimal realizable generators and checks basis exchange against the predicted result. The realization test uses raw reachability. The same-closure transfer lemma in the paper justifies testing realizability in the ground DAG.

Recorded checks cover 1,108 DAG orders, including all 1,024 forward-edge subsets on five vertices and 80 seeded seven-vertex DAGs. The checker verifies 5,261 ground relations in the positive case and 384 obstructions. The latter include 38 strict, 12 disjoint equality and 334 overlapping equality cases. The exhaustive positive fixtures include a defined pair with a larger descendant set and additional pair labels whose LCAs are undefined.

The TeX was rendered into the accompanying PDF. The Lean draft states the transfer lemma, partition bases, both obstructions, classification and positive existence. It encodes DAG LCA data in a partial order. Every proof remains marked with `sorry`. Lean and Comparator were deferred.
