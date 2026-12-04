# Exact reconstruction of level-two bloblets from displayed quartets

This draft advances [allman2023.2](../../../questions/allman2023.2.json). It takes a complete displayed-quartet table of a binary outer-labeled planar galled bloblet with one or two hybrid nodes. It returns a binary network displaying exactly that table, or rejects it. The deterministic algorithm takes $O(n^4)$ indexed operations and $O(n^2)$ working space beyond the input.

Run `python -B code/run.py quartets.json` with Python 3.10 or later. For example, the following complete four-taxon table displays two quartet splits:

```json
{"taxa":["a","b","c","d"],"quartets":[[["a","b","c","d"],[0,2]]]}
```

Split codes 0, 1 and 2 pair the first label with the second, third and fourth label, respectively. The command returns the leaf circular order, the leaves attached to hybrid nodes and the chord endpoint gaps, if there is a chord. Each chord gap is written as its neighboring leaves in circular order. A level-one result is a cycle with one hybrid leaf. A level-two result has a chord and one hybrid leaf on each outer path. The optional `--level 1` or `--level 2` searches only representatives at that level. The data can admit both.

The algorithm uses exact displayed-quartet support. Its input can be derived from population concordance factors when the assumptions in the [research note](RESEARCH_NOTE.md) apply. The canonical mixed-graph form is identified by the returned representative. Edge lengths and exact hybrid locations or counts can remain ambiguous.

The [manuscript](docs/paper.pdf), [verification report](VERIFICATION.md) and [standalone archive](palomar-source.zip) accompany the reference code. The [checksum](palomar-source.sha256) verifies the standalone archive. Eight Lean Solution proofs remain unfinished and compilation was deferred. The-Anh Vu-Le directed the work. OpenAI Codex drafted the mathematical result, manuscript, reference, checks and Lean statements.
