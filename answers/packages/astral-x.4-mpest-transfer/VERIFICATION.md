# Verification

`python checks/verify.py` emits [results.json](checks/results.json).
It checks 1,200 compact rectangle counts, 1,856 species ancestor
bins and 810 branch gradients. It compares two grouped algorithms
against separate gene-triplet enumeration in 162 inputs, and
checks three analytic fits, including an increasing ray and no
coverage. It also checks a balanced 128-species tree with a comb
gene, and a rooted Newick input of depth 1,200.

The pinned MP-EST v3 fixed-tree score on three synthetic genes
with one incomplete gene is `-14.945767`. The indexed reference
matches the native binary's six printed decimals. Source commit
and output appear in [native-results.json](checks/native-results.json).
To replay, pass `--native-mpest /path/to/mpest --scratch /path/to/scratch`.
Native verification used GCC with the pinned source and system
math library.

The TeX draft was rendered with Tectonic. The default and native
checks were rerun from the standalone deterministic archive.
The Palomar schema, immutable pins and source statement alignment
passed. Nine Solution proofs remain unfinished. Lean elaboration,
Comparator and axiom auditing remain deferred.
