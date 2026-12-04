# Weighted reticulation paths encode semi-binary orchards

Draft answer to [reichling2026.1](../../../questions/reichling2026.1.json). The leaf path counts and Cardona's total reticulation path count are augmented by an indegree-weighted reticulation count and a root-child bit. They recover a semi-binary orchard network even among semi-binary networks with stacks and arbitrary root degree. For binary roots the extra bit can be omitted. The unchanged Cardona representation has a within-orchard collision.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Research record](docs/RESEARCH.md)
- [Decoder](src/encoding.py) and [exact checker](checks/verify.py)
- [Lean draft](lean/README.md) and [submission archive](SUBMISSION.md)

Run `python -B checks/verify.py` from this package directory. Four Lean proofs are unfinished. Lean and Comparator compilation are deferred.
