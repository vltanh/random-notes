# Reusing SDP certificates after BME cherry contractions

Question `skums2026.3` asks for warm starts, model reuse and adaptive stopping across SDPTree's agglomerative solves.

The draft lifts any constrained reduced SDP solution through a batch of committed cherries and preserves the exact BME objective up to the known cherry constant. This transfers cuts and lower bounds, which can certify an early stop using a rounded tree. A separate balanced-cap construction turns the previous iterate into a feasible point after a full pairing batch.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and implementation audit](RESEARCH_NOTE.md)
- [Executable checks and formalization status](VERIFICATION.md)
- [Pinned Palomar source archive](palomar-source.zip) and [checksum](palomar-source.sha256)

Pavel Skums posed the question and developed SDPTree. The-Anh Vu-Le directed the work. OpenAI Codex helped develop the proofs and drafted the manuscript, checks and Lean package.
