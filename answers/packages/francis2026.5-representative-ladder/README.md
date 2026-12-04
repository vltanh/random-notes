# Representing conflicting rooted triples by normal networks

This package answers `francis2026.5` under weighted displayed-triple
coverage. The deterministic algorithm selects and relabels a binary normal
template and returns its certified input weight. The asymptotic guarantee
approaches 88.56% with a family using order-square-root many reticulations.
The finite certificate is computed from the slot sizes.

The proof is in [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
The [source audit](docs/RESEARCH.md) gives the published comparison and
scope. The prototype uses the Python standard library.

```sh
python checks/verify.py
python src/representative.py checks/example.json
python src/representative.py checks/example.json --cap 1
python checks/build_submission.py
```

The input declares `taxa` and a list of `triples`. A row `[a,b,c,w]`
means weight `w` on the triple `ab|c`. Labels range from 0 to
`taxa-1`, and weights may be nonnegative integers or rational strings.
The optional cap limits the number of reticulations. Negative node IDs in
the returned adjacency map denote internal vertices. The reported weight
counts certified displayed rows, a lower bound on the graph's full
displayed weight.

The pinned standalone Lean and Palomar archive has four unfinished
proofs. Lean and Comparator compilation were deferred.
