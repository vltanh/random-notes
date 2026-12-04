# Strong-duplication scores for unresolved gene trees

O'Meara’s nonparametric species delimitation originally evaluates its conflict score only on bifurcating gene trees. This package evaluates that score over all binary refinements of an unresolved rooted locus against a fixed binary species tree and sample assignment.

The minimum for each polytomy is the largest root-to-tip sum of child-LCA markers after merging repeated terminal-species markers, minus one. The package also computes the maximum. Every integer between the two endpoints is attainable at a locus. It can return a minimizing binary tree with the original sample labels and clades.

- [Paper](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md).
- [Scorer](src/strong_duplications.py), [example input](checks/example.json), and [check](checks/verify.py). Run `python src/strong_duplications.py checks/example.json` for the example and `python checks/verify.py` for the independent enumeration and a 20,000-child star. The scorer uses the Python standard library. A tree is a nested array of children, with strings for its leaves. Gene trees may have nonbinary internal vertices. Each sample occurring in a gene tree has a species assignment. The optional locus weight is an exact nonnegative rational string.
- [Draft Lean](lean/StrongDuplications/Main.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz). Three proof obligations are marked unfinished. Lean compilation and Comparator are deferred.

Brian O’Meara posed the question and implemented the Brownie method using Sanderson’s modification of the Zmasek–Eddy algorithm. This package credits the published polytomy algorithms in the audit. OpenAI Codex derived and checked the closed scoring formulas under vltanh’s direction.

The result supplies the conflict evaluator for fixed candidate species trees and leaves the separate within-species triplet calibration and native Brownie integration to their own implementations.
