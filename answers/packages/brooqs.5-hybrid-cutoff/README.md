# Hybrid-component recovery from gene tree branch lengths

This partial answer to brooqs.5 uses pairwise coalescence-time support endpoints on a positive dated network with one ordered reticulation cycle and attached trees. Every root placement is covered, including a direct edge from the cycle source to the hybrid. Branch lengths can come from unrooted weighted gene trees with a common clock in each locus and contemporaneous representatives.

The main results include a spectral-method-independent hybrid decoder, exact latent cutoff ratios under independent positive locus-wide rate variation, and a finite-locus binomial error bound allowing bounded measurement errors and a given budget of corrupt loci. The paper also connects the population cutoffs to Bordewich et al.'s theorem on normal networks and shortest up-down distances.

- [Paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and literature audit](SOURCE_AUDIT.md)
- [Python decoder](checks/cutoff.py) and [synthetic checks](checks/verify.py)
- [Lean statements](lean/HybridCutoff/Main.lean) and [Palomar manifest](lean/palomar/HybridCutoff/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The Python implementation has no third-party dependency. Its labels can be integers or strings. Give the cyclic order as a list and each locus as a dictionary keyed by unordered pairs. Divide patristic distances by two before calling the routine. The tolerance is in the same units as the inputs.

    from sys import path
    path.insert(0, "checks")
    from cutoff import decode_with_root, fit, pair

    cycle = ["A", "B", "C", "D"]
    cutoffs = {
        pair("A", "B"): 12, pair("A", "C"): 12, pair("A", "D"): 12,
        pair("B", "C"): 7, pair("B", "D"): 7, pair("C", "D"): 3,
    }
    assert decode_with_root(cycle, cutoffs, 0) == ("D", "A")

For a sample call fit with the list of locus dictionaries, a nonnegative max_bad corruption budget, and the tolerance in the paper. It returns the inferred hybrid and estimated pair cutoffs. Unmatched extremum patterns can return None. The finite guarantee presupposes a correct cyclic order and the stated cutoff separation. The general positive-multiplier result identifies ratios from population laws. A finite-data continuation method for general rate distributions and clock variation within a locus remain open.

    python checks/verify.py

The checks cover 4,065 exact oriented networks across all three placement patterns, two support perturbations per network, five simulated parental-coalescent fixtures, binomial tails, and exact negative-moment ratios. All six Lean targets have unfinished proofs. The Lean scope includes the support mixture, cyclic decoder, rate-ratio target, and finite corruption bound. The normal-network corollary uses the published reconstruction theorem and is recorded in the manuscript. Lean compilation, Comparator, and independent review are deferred.

Shayesteh Arasti and Siavash Mirarab posed the question. OpenAI Codex derived the argument, implemented the decoder and drafted its Lean statements under vltanh’s direction.
