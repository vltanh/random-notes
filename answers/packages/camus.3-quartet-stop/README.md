# A confidence rule for the CAMUS reticulation budget

This draft addresses the statistical stopping clause of [camus.3](../../../questions/camus.3.json). It uses simultaneous quartet certification and selects the least compatible reticulation budget covering the certified non-base quartets. Exact-count recovery is proved for separated witnesses under a displayed-tree coalescent mixture and a correct base. An eight-taxon weighted quartet instance verifies that a first adjacent equality in the CAMUS score can halt too early. Comparative empirical accuracy is still open.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original papers and prior-work audit](docs/SOURCES.md)
- [Finite checks](checks/verify.py), runnable with Python 3
- [Lean definitions](lean/CamusQuartetStop/Defs.lean), [draft theorems](lean/CamusQuartetStop/Main.lean), and [Palomar metadata](lean/palomar/CamusQuartetStop/formalization.yaml)

The `lean/` directory is a standalone source project. The toolchain and all Lake dependency revisions are pinned. The eight Lean proof bodies remain open and Challenge records corresponding placeholders. Solution imports the local draft and connects each aligned target. Lean compilation, kernel verification, and Comparator replay were deferred.

The Lean model uses the finite joint distribution of one locus and its independent-locus product. An interface for compatible edge families and their single-edge quartet gains captures CAMUS Lemma 1 as used in the manuscript. The statement about independent witnesses inside separate clades uses the recipient subtree and laminarity, and the concrete plateau uses explicit rooted edge moves and quartet split tests. The hidden-gall statement formalizes equality of the two stem-entrance mixture laws. The manuscript explains why that local equality yields equality of full topological genealogy laws.

James Willson and Tandy Warnow posed the question and proved the CAMUS quartet decomposition. The triangle reduction is credited to Allman, Baños, Garrote-López and Rhodes. The-Anh Vu-Le directed the project work. OpenAI Codex developed the statistical rule, plateau construction and draft package.
