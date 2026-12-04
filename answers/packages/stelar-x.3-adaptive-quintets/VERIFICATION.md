# Verification

`python checks/verify.py` emits [results.json](checks/results.json).
The check constructs every labeled unrooted binary topology on four
through seven taxa and checks quartet reconstruction and all possible
root edges for five through seven taxa. By direct restriction it
checks that each quintet distinguishes the three adjacent root edges
at exactly three internal vertices.

The probability checks use rational arithmetic. They recover all
105 five-taxon rooted topologies at eight internal parameter triples
each, verify 15 lineage-count distributions, and reproduce the known
quartet marginal for a concrete rooted quintet. Two simulated samples exercise the complete adapter. A six-taxon
example uses rounded exact probabilities stratified by the omitted
taxon. These checks complement the proofs.

The TeX draft was rendered with Tectonic. The Palomar package was
rebuilt deterministically, validated against the included metadata
schema, and the Python checks were rerun from the extracted archive.
The Lean pins and the alignment of ten Challenge and Solution theorem
statements were inspected as source. Ten Solution proofs are
unfinished. Lean compilation, Comparator, axiom auditing, and native
STELAR-X runtime are unverified. No external submission was made.
