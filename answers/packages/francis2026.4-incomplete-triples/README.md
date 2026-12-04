# Compatibility of incomplete rooted triples

For `francis2026.4`, this package decides whether incomplete rooted-triple
observations can be realized by a binary normal network without
near-reticulations on the stated taxon set. On success it returns a network
of minimum reticulation count, with optional checking for a second
realization. It accepts positive-only inputs and inputs with explicit
absences.

The proof is in [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
The [source audit](docs/RESEARCH.md) gives published scope and limitations.
Install the pinned Python dependency in a virtual environment.

```sh
python -m pip install -r requirements.txt
python checks/verify.py
python src/incomplete_triples.py checks/example.json --ambiguity
python checks/build_submission.py
```

A row `[a,b,c]` means `ab|c`. The field `taxa` declares the positive
label count and labels range from 0 to `taxa-1`. The optional lists
`present` and `absent` contain known statuses. The remaining rows are free.
The returned directed graph is an adjacency list in topological order.
Its last `taxa` entries are leaves in label order. A cap restricts the
candidate reticulation count. The optional timeout applies to each solver
call and gives an `unknown` status if that call cannot finish.

The Lean and Palomar project is pinned and has four unfinished proofs.
Lean and Comparator compilation were deferred.
