# Encoding semi-directed networks at every bounded level

For each $k\ge2$, a binary semi-directed network of level at most $k$
is uniquely determined by its $5k$-leaf induced subnetworks, including
among competitors of higher level. The proof uses one marker per
occupied generator side and at most one additional marker. It applies
to every level without listing the generators. The sharp arity and
the proposed $k+2$ bound remain open at higher levels.

[PDF manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
The manuscript also gives a polynomial-time adaptive query algorithm
for every fixed level.

## Checks

Run the example and the deterministic checks.

    python3 encoding.py examples/level-four.json
    python3 checks/verify.py

The executable decodes the ordered leaves on each side of a simple
generator from the marked restrictions, allowing independently
relabelled interior vertices and permuted edge lists in the answers.
The fixture supplies a synthetic oracle. The checks also calculate
up-down path restrictions directly in the realized mixed networks.
Recovery of the tree of blobs and discovery of an unobserved seed
are in the manuscript.

## Lean and Palomar

The pinned draft formalizes the source-component count, the orientation
of a marked side, the marker budget, and order recovery from pairs.
It translates aligned generator decorations into finite words. Network
normalization, the source graph and encoding results, and whole-network
gluing enter the manuscript argument. Six Lean theorem bodies are
unfinished. Lean and Comparator compilation were deferred.

The [standalone Palomar source package](submission/palomar-submission.tar.gz)
contains Challenge, Solution, Comparator metadata, manuscript, executable,
and checks. [SHA-256 checksum](submission/SHA256SUMS).

Holtgrefe, Huber, van Iersel, and Moulton posed the question.
The-Anh Vu-Le directed the research with OpenAI Codex assistance.
