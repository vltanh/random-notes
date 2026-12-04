# Exact sampling and normalization for tropical radial tree laws

This draft answers [monod2026.1](../../../questions/monod2026.1.json) with explicit non-uniform laws on palm tree space. It treats a known radial kernel under specified references, gives exact star-centered normalizers and a direct sampler on rooted equidistant trees, and constructs a gamma-mixture envelope for sampling at any center. It also gives an exact enumerative sampler for the full unrooted distance quotient under Euclidean reference volume.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Palomar source](palomar-source.zip) and [checksum](palomar-source.sha256)

The standard-library reference accepts JSON with a leaf count of at least three, a positive scale and power, and an optional center specified in lexicographic leaf-pair order. The rooted mode accepts ranked-gap and quotient Euclidean reference volume. The full unrooted mode uses quotient Euclidean volume and enumerates topologies, so it is intended for small leaf sets. Samples are quotient representatives with largest coordinate zero. The sampler uses floating-point weights and pseudorandom draws.

```bash
python code/sample.py examples/equidistant-centered.json
python code/sample.py examples/unrooted-quotient.json
python checks/verify.py
```

Anthea Monod, Bo Lin, Ruriko Yoshida and Qiwen Kang posed the question. The-Anh Vu-Le directed the research with OpenAI Codex assistance. Seven Lean proofs remain unfinished. Lean and Comparator were deferred.
