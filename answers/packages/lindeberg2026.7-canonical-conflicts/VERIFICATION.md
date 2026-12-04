# Verification

The reference solver annotates plus closure with an input explanation for each conclusion, shrinks one bad-edge core at a time, and uses those cores in bounded-budget exact search. The independent checker saturates with the direct rules, constructs the canonical quotient and checks its actual least common ancestors. It enumerates all candidate subsets of each small relation and compares optimum sizes.

The recorded checks cover 190 optima, 12,660 subsets, 5,752 closure explanations, 6,335 fixed-scaffold feasible subsets, 80 conflicts, and eight members of the sharp family. A regression fixture verifies that deleting a raw equality arc can make a realizable input unrealizable.

The manuscript PDF was rendered from the checked-in TeX. Seven matching Lean declarations express the greatest subset, nonempty lower bound, sharp path construction, fixed-edge core existence, and sound exact branching under the source conditions. They use (X1) and (X2) for realizability by the cited source theorem. All seven proofs use `sorry`. Lean and Comparator were deferred.
