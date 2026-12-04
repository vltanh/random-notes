# Verification

Run `python checks/verify.py` from the package root. The verifier computes the source closure by literal full saturation and independently compares both nontrivial and singleton comparisons against the reachability formula. It checks every loop-free directed graph on one through four vertices, 4,165 graphs in total, and checks a binary tree realization directly from the source's strict-versus-equal clauses.

Exhaustive subgraph checks confirm 3,705 subset/closure equivalences and 117 exact minimum generators. Separate fixtures give strongly connected yes and no instances at the Hamiltonian budget and test a condensation with transitive shortcuts. [Recorded results](checks/results.json)

The manuscript PDF was rendered from the checked-in TeX. The standalone archive contains the reference solver, checks, proof draft and exact immutable Lean pins. The nine formal targets cover the directed closure identity, realizability ranks, strong connectivity budget and quotient cover facts. Polynomial closure and standard graph complexity premises are cited in the paper. All nine proofs currently use `sorry`. Lean and Comparator were deferred as requested.
