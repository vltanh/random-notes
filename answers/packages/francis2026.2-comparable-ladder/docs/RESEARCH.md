# Source and scope for francis2026.2

- Francis and Semple ask in Section 7 p. 19 question (i) how far comparable
  near-siblings must be excluded for reconstruction from displayed rooted
  triples. Their Theorem 1.3 excludes both kinds of near-reticulation.
  Lemma 3.1's collision proof assumes the two near-siblings are
  noncomparable. Their Figure 8 shows a collision with both comparable
  near-siblings and a near-stack. The authors specifically ask about
  extending the arc from the upper reticulation to the other parent of
  the lower reticulation. [Version of record](https://doi.org/10.1007/s00285-026-02483-2)
- Linz and Semple prove reconstructibility for all binary normal networks
  from triples together with four-leaf caterpillars, and give a collision
  for triples alone in Figure 1. Their Theorem 2 uses both data types.
  [Primary paper](https://doi.org/10.1007/s00285-020-01533-7)
- The finite check uses the isolation reduction that preserves normality
  in Bordewich, Huber, Moulton and Semple, Lemma 3.2, also used in the
  proof of Lemma 5.1 of the question source.
  [Primary paper](https://doi.org/10.1007/s00285-018-1218-x)

The catalogue and all-state PR search found no earlier package on this
specific elongation or the possible slot pairings. The related complete
image recognizer works on normal networks without any near-reticulations.
[PR #1956](https://github.com/vltanh/phylogenetics-open-questions/pull/1956)

The new proof covers extensions by ordered lists of independent rooted
binary trees attached along subdivided sides. Each fresh label has a
six-coordinate signature of triples involving two old labels. It can
preserve the collision only in one of seven matches. The same-slot
anchor recovers all within-slot grafts and their order, and switching
checks sufficiency. The source's requested stretch with a pendant graft
breaks this collision; the classification permits the other core to
put that graft anywhere.

The finite census finds no collision within the binary normal subclass
with no near-stack and no noncomparable near-siblings, up to six leaves
and two reticulations. Both single-leaf elongations of the left core are
unique in the broader five-leaf binary normal census at the same
reticulation cap. The attempted six-leaf search provides no evidence
about larger reticulation counts. Additional interactions through
reticulation arcs, other core topologies and unbounded class-wide
identifiability remain open.

No external biological data were used. The examples and exact census
are combinatorial. No independent mathematical review or formal proof
compilation is claimed.
