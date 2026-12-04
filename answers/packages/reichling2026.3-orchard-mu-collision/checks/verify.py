"""Verify the written adjacency lists, every reduction, and graft extensions."""

from collections import Counter
from itertools import product
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from collision import (LEAVES, LEFT, LEFT_SEQUENCE, RIGHT, RIGHT_SEQUENCE,
                       check, grow_leaf, incoming, path_vectors, reduce, validate_network)


def composite(bits):
    network = {}
    labels = ()
    steps = ()
    slots = []
    for index, bit in enumerate(bits):
        fixture, sequence = (LEFT, LEFT_SEQUENCE) if bit == 0 else (RIGHT, RIGHT_SEQUENCE)
        renamed = {v: f"{index}:{v}" for v in fixture}
        network.update({renamed[v]: tuple(renamed[u] for u in out) for v, out in fixture.items()})
        labels += tuple(renamed[v] for v in LEAVES)
        steps += tuple(tuple(renamed[v] for v in pair) for pair in sequence)
        slots.append(renamed["root"])
    while len(slots) > 1:
        stem = f"scaffold:{len(network)}"
        network[stem] = (slots.pop(), slots.pop())
        slots.append(stem)
    return network, labels, steps


def many_copies():
    k = 4
    reference = None
    distinguishing = set()
    for bits in product((0, 1), repeat=k):
        graph, labels, steps = composite(bits)
        validate_network(graph, labels)
        vectors = path_vectors(graph, labels)
        if reference is None:
            reference = vectors
        assert vectors == reference
        parents = incoming(graph)
        signature = tuple(len(parents[parents[f"{i}:a"][0]]) for i in range(k))
        assert signature not in distinguishing
        distinguishing.add(signature)
        working = graph
        for step in steps:
            working = reduce(working, *step)
        assert len(working) == 2 * k - 1
        assert max(map(len, incoming(working).values())) == 1
    print(f"All {len(distinguishing)} variants on {7 * k} leaves share every path count")


def compare_lean_fixture():
    source = Path(__file__).resolve().parents[1] / "lean" / "OrchardMu" / "Defs.lean"
    text = source.read_text()
    names = ("root", "sL", "sR", "sAC", "sXY", "u", "pA", "pC", "pXY", "pX",
             "pY", "X", "Y", "x", "y", "A", "B", "C", *LEAVES)

    def literal_pairs(name):
        definition = text.split(f"def {name} ", 1)[1].split("\ndef ", 1)[0]
        return tuple((int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", definition))

    shared = set(literal_pairs("commonArcs"))
    for name, graph, steps in (("left", LEFT, LEFT_SEQUENCE), ("right", RIGHT, RIGHT_SEQUENCE)):
        assert shared | set(literal_pairs(name)) == {
            (names.index(v), names.index(u)) for v, out in graph.items() for u in out
        }
        assert literal_pairs(name + "Certificate") == tuple(
            (names.index(a), names.index(b)) for a, b in steps
        )
    print("Lean adjacency literals and certificates match the checked Python fixtures")


def main():
    for n in range(7, 18):
        left, right = LEFT, RIGHT
        sequence_l, sequence_r = LEFT_SEQUENCE, RIGHT_SEQUENCE
        labels = LEAVES
        for k in range(7, n):
            new = f"new-{k}"
            stem = f"stem-{k}"
            left = grow_leaf(left, "d", stem, new)
            right = grow_leaf(right, "d", stem, new)
            labels += (new,)
            sequence_l = ((new, "d"),) + sequence_l
            sequence_r = ((new, "d"),) + sequence_r
        vectors = check(left, right, labels, sequence_l, sequence_r)
        assert max(Counter(vectors.values()).values()) == 2
    left_count = len(incoming(LEFT))
    print(f"Core collision verified on 7 leaves and {left_count} vertices")
    print(f"Both written orchard certificates pass all {len(LEFT_SEQUENCE)} steps")
    print("Vertexwise path counts and nonisomorphism verified for 7 through 17 leaves")
    many_copies()
    compare_lean_fixture()


if __name__ == "__main__":
    main()
