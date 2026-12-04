# Finite orchard covering for rooted binary level-one networks

This partial answer to kollmann2026.3 gives an exact structural criterion for rooted binary level-one networks. An orchard cover is finite exactly when there is no direct source-to-hybrid arc whose other arm has three or more interior vertices. Every failure has a displayed rooted triple that no minimal CPS reduces. Every passing network gives a minimal CPS with a common surviving leaf for each target it displays, including targets on proper subsets of the labels.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original formulation and prior work](SOURCE_AUDIT.md)
- [Structural decision and constructive decoder](checks/level_one.py) and [exact verification](checks/verify.py)
- [Draft Lean statements](lean/LevelOneCover/Main.lean) and [Palomar targets](lean/palomar/LevelOneCover/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The binary network API uses a root label and an arc set, with distinct string identifiers for vertices. For example, from the package directory:

    python checks/verify.py

The check builds 25 finite level-one networks, including compound examples, tests 15,224 common survivor constructions, and verifies eight explicit uncovered triples. The structural decision uses only cut edges and directed cycle arms. The implementation can construct a sequence given a displayed target tree, without a supplied switching.

For higher-level binary orchard networks, the paper records a polynomial-hierarchy upper bound for deciding finiteness. The full structural characterization beyond level one, nonbinary networks, and the value of the minimum finite covering number remain open. Five draft Lean proofs are unfinished. Lean compilation, Comparator, and independent mathematical review are deferred.

Bálint Kollmann, Yukihiro Murakami and Takatora Suzuki posed the question. OpenAI Codex derived the criterion and construction, checked their behavior and drafted the Lean under vltanh’s direction. The base reduction and display definitions are reused from the companion package on question kollmann2026.4.
