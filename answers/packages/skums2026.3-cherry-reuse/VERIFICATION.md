# Verification

Run `python checks/verify.py` from the package root and compare the output with [results.json](checks/results.json). It checks 600 direct tree expansions, 400 objective identities, 986 pulled-back linear cuts and 45 arbitrary balanced fractional warm starts, plus 45 exact locked-cherry round trips. It independently verifies the published SDP constraints with rational arithmetic and also tests the lift on a native fractional point that violates a deepest cherry inequality.

The reference program provides the affine lift, dissimilarity contraction, cut coefficient transfer, score and stopping calculations and balanced feasible compression. When the reduced height cap equals the old cap, the caller imposes the tighter parent-specific McCormick bounds stated in the manuscript. The program takes feasible SDP points as inputs and runs no SDP solver.

Run `python checks/build_archive.py` to reproduce the standalone archive and checksum. The PDF was rendered with Tectonic. The pinned Lean draft has ten unfinished proofs in each of Challenge and Solution. It covers the affine and diagonal-shift identities, coefficient pullback, score and stopping bounds, and the balanced repair algebra. The full native feasibility and cone preservation proofs are in the manuscript. Lean and Comparator compilation, elaboration and axiom auditing are deferred.
