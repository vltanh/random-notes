# The exact height and matrix-merge tradeoff in LvD

This draft answers [lvd.6](../../../questions/lvd.6.json). For each height cap, it computes the fewest Type V matrix–matrix merges among all legal LvD decompositions of the input rooted binary phylogeny. The algorithm works on boundary signatures and returns an attaining schedule.

Any phylogeny of height $L$ requires at least $\max(0,L-H)$ Type V merges under a decomposition cap $H$. A rooted caterpillar attains this bound at every feasible height. For 32 tips, the first feasible height is six and requires 25 Type V merges. A cap of seven saves one. Height 31 first permits zero. For an eight-tip tree with a four-tip caterpillar below each root edge, height four requires two Type V merges and height five permits zero.

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Primary-source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

Use Python 3.10 or later with the standard library.

```bash
python code/optimize.py examples/caterpillar-eight.json 6 --schedule
python checks/verify.py
```

Tree input is a nested binary JSON array with named leaves. Height counts the number of merges above an edge, so an original edge has height zero. The output gives all improvements up to the supplied cap. With `--schedule`, the merge tree uses stable preorder vertex IDs for the original edges. The method gives an exact static schedule. Actual likelihood runtime also depends on alphabet size, layout and other implementation choices.

David Bryant, Celine Scornavacca and David L. Swofford posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. Eleven Lean targets remain unfinished, and Lean and Comparator were deferred.
