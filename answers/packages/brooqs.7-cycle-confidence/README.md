# Anytime confidence for BROOQS cycle resolutions

This package answers brooqs.7 for complete gene trees on fixed representatives of a given component partition. It provides a time-uniform confidence set of candidate circular orders and hybrid labels. It also provides a smaller held-out confirmation test for one independently proposed cycle. Under the positive single-cycle NMSC, the order is recoverable at any cycle size and the hybrid is recoverable for at least five components. Four-component hybrid ambiguity, gene-tree estimation bias and same-stream tree-of-blobs selection remain outside the certificate.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Python implementation](checks/confidence.py) and [checks](checks/verify.py)
- [Lean statements](lean/CycleConfidence/Main.lean) and [Palomar registration](lean/palomar/CycleConfidence/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The Python code consumes one dictionary per gene. Each key is an increasing tuple of four integer component labels, and each value is 0, 1, or 2 according to whether the smallest label pairs with the second, third, or fourth label. Restrict each gene to the fixed representatives before building the dictionary. No third-party package is needed.

For one proposal fixed before seeing the analysis genes:

    from fractions import Fraction
    from confidence import Evidence, sparse_tests

    order = (0, 1, 2, 3, 4, 5)
    tests = sparse_tests(order, proposed_hybrid=0)
    analysis = Evidence(tests, Fraction(1, 20))
    for row in held_out_gene_quartets:
        analysis.observe(row)
    confirmed = analysis.checkpoint(track_strength=True) == tests
    evidence_p = analysis.conjunction_p()

To assess several proposals using the same analysis stream, use simultaneous(labels, alpha), observe each locus, and pass checkpoint() to candidates(labels, crossed). Use limit=2 when you need at most two witnesses of ambiguity. The tree alternative stays possible unless unique_minima(crossed) is nonempty. Repeat checkpoints at any chosen time. The rule retains any previously crossed comparison. The held-out conjunction p-value takes the maximum across its required signs and uses the strongest evaluations recorded at checkpoints.

    python checks/verify.py

Validation covers 400 exact e-value recurrences, 12 exact stopped-null distributions, 160 rational NMSC cycle fixtures, a correlated 600-locus marginal-data replay, and 1,200 complete simulated Kingman gene trees. All nine Lean statement targets are unfinished. The Lean interfaces take the quartet-law sign statements as hypotheses. The paper relates those statements to the NMSC and explains the computational implementation. Lean compilation, Comparator and independent mathematical review are deferred.

Shayesteh Arasti and Siavash Mirarab posed the question. OpenAI Codex derived the finite confidence and sparse confirmation results, wrote the checks and drafted the Lean statements under vltanh's direction.
