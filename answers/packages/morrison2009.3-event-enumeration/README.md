# Counting and indexing optimal event scenarios along an anchored alignment

Question [morrison2009.3](../../../questions/morrison2009.3.json) asks how to enumerate all optimal histories in an event-based phylogenetic alignment. For a supplied event library, the algorithm minimizes rational costs, counts all optimal selected sets, and retrieves a scenario at any rank without generating earlier scenarios. It stores coverage flags and reachability across the current frontier, so the bound depends on which constraints cross the chosen event order. The accompanying hardness reduction shows that unrestricted optimization is NP-hard and counting can be #P-complete even when the optimum cost is known. [Morrison, pp. 142–144](https://doi.org/10.1007/s00606-008-0072-5)

The signed affine compiler gives an exact reduction from ancestral presence/absence reconstruction on a fixed tree and alignment. It preserves all optimal occupancy matrices, including ties at zero gap costs. The broader task of generating a complete library of plausible molecular events and constraints remains open. [Tule et al., §2.1 and §3.4](https://doi.org/10.1093/bioinformatics/btae254)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Scenario solver](checks/solve.py), [input example](checks/example.json), and [affine compiler](checks/affine.py)
- [Computational replay](checks/verify.py) with 405 exhaustive relative-order cases, 56 affine alignment contrasts, and a (2^{2000})-scenario count compressed into 6,001 states
- [Draft Lean](lean/EventFrontiers/Main.lean) and [Palomar descriptor](lean/palomar/EventFrontiers/formalization.yaml). Five proof bodies, Lean compilation, and Comparator execution are deferred.
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS). Pins Lean v4.37.0-rc1, Mathlib at 31ce06eaadf4a200c0e1407c5f10953cf606b8f8, and transitive Lake revisions.

From this package directory with Python 3.11 or newer:

    python3 checks/solve.py checks/example.json --limit 3
    python3 checks/verify.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

The event order in JSON determines the frontier and rank order. A `requires` rule lists the event and then its prerequisite. A precedence arc is enforced only when both endpoints are selected. Use fraction strings for exact rational costs.

David A. Morrison posed the question. The-Anh Vu-Le directed this contribution with OpenAI Codex assistance in research, checking, and drafting.
