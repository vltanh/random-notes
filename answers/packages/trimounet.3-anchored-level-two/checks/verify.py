"""Exact generator parsing, marker projection, and ambiguity checks."""

from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from assembly import GENERATORS, assemble, build, discover_seed, incoming, partial_order, restrict, voted_oracle


def case(kind, rng, n):
    g, sink_names = GENERATORS[kind]
    sinks = tuple(f"anchor-{i}" for i in range(len(sink_names)))
    words = [[] for _ in g]
    extra = "orientation" if kind in ("2c", "2d") else None
    if extra is not None:
        words[0 if kind == "2c" else 2].append(extra)
    for i in range(n):
        words[rng.randrange(len(g))].append(f"t-{i}")
    labels = [*sinks, *(x for word in words for x in word)]
    rng.shuffle(labels)
    graph = build(kind, sinks, words)
    seen = []

    def oracle(query):
        seen.append(query)
        assert 2 <= len(query) <= 4
        return restrict(graph, labels, query)

    result, calls = assemble(labels, kind, sinks, extra, oracle)
    assert result == tuple(map(tuple, words)), (kind, words, result)
    assert len(seen) == calls <= len(labels) + n * n.bit_length()
    return calls


def iso(graph, other):
    def desc_signature(g):
        inc = incoming(g)

        @lru_cache(None)
        def sig(v):
            if not g[v]:
                return (v,)
            return (len(inc[v]), tuple(sorted((sig(u) for u in g[v]), key=repr)))

        return {v: sig(v) for v in g}

    first, second = desc_signature(graph), desc_signature(other)
    candidates = {v: [u for u in other if second[u] == first[v]] for v in graph}
    queue = sorted(graph, key=lambda v: len(candidates[v]))

    def match(index, image, used):
        if index == len(queue):
            return len(used) == len(other)
        v = queue[index]
        for u in candidates[v]:
            if u in used:
                continue
            if any((a in graph[v]) != (b in other[u]) or
                   (v in graph[a]) != (u in other[b]) for a, b in image.items()):
                continue
            image[v] = u
            if match(index + 1, image, used | {u}):
                return True
            del image[v]
        return False

    return match(0, {}, set())


def missing_pair():
    kind = "2c"
    anchors = ("s", "t")
    one = (("orientation", "x", "y", "j"), ("i",), (), (), (), ("k",))
    two = (("orientation", "y", "x", "j"), ("i",), (), (), (), ("k",))
    graph, changed = (build(kind, anchors, w) for w in (one, two))
    labels = [*anchors, *(x for w in one for x in w)]
    count = 0
    for n in (3, 4):
        for q in combinations(labels, n):
            same = iso(restrict(graph, labels, q), restrict(changed, labels, q))
            if not {"x", "y"} <= set(q):
                assert same
            count += int(same and not {"x", "y"} <= set(q))
    assert not iso(restrict(graph, labels, (*anchors, "x", "y")),
                   restrict(changed, labels, (*anchors, "x", "y")))
    return count


def seed_search(rng):
    count = 0
    for kind, (arcs, sinks) in GENERATORS.items():
        for _ in range(10):
            witness = tuple(f"w-{i}" for i in range(len(sinks)))
            words = [[] for _ in arcs]
            for i in range(8):
                words[rng.randrange(len(arcs))].append(f"leaf-{i}")
            if kind == "2d":
                words[2].append("witness")
            truth = build(kind, witness, words)
            labels = [v for v in truth if not truth[v]]
            rng.shuffle(labels)
            oracle = lambda marker: restrict(truth, labels, marker)
            inferred, chosen, orientation, queries = discover_seed(labels, oracle)
            result, _ = assemble(labels, inferred, chosen, orientation, oracle)
            assert inferred == kind
            assert queries <= (len(labels) - 1) * (len(labels) - 2) // 2
            assert iso(truth, build(inferred, chosen, result))
            count += 1
    return count


def partial_examples(rng):
    labels = tuple("abcdef")
    for _ in range(200):
        orientation = list(labels)
        rng.shuffle(orientation)
        relations = [edge for edge in combinations(orientation, 2) if rng.randrange(2)]
        all_orders = [perm for perm in permutations(labels)
                      if all(perm.index(a) < perm.index(b) for a, b in relations)]
        chosen, unique = partial_order(labels, relations)
        assert chosen in all_orders
        assert unique == (len(all_orders) == 1)
    try:
        partial_order("abc", (("a", "b"), ("b", "c"), ("c", "a")))
    except ValueError:
        pass
    else:
        raise AssertionError("cycle improperly accepted")


def main():
    rng = Random(202613)
    queries = 0
    for kind in GENERATORS:
        for _ in range(40):
            queries += case(kind, rng, rng.randint(5, 45))
    print(f"160 exact assemblies spanning all four generators, {queries} distinct marker queries")
    print(f"Adjacent swap invisible in {missing_pair()} trinet/quarnet restrictions omitting its pair")
    print(f"{seed_search(rng)} exact scaffold-free seed searches on simple networks")
    partial_examples(rng)
    print("200 partial comparison graphs matched exhaustive topological-order checks")

    graph = build("2a", ("a",), (("b",), ("c",), (), (), ()))
    labels = frozenset("abc")
    wrong = {"root": set(labels), **{x: set() for x in labels}}
    majority = voted_oracle(lambda q: [wrong, graph, None, graph])
    assert majority(labels) == graph
    tie = voted_oracle(lambda q: [wrong, graph, None])
    assert tie(labels) is None
    print("Majority oracle accepts the correct marker with erasures and rejects ties")


if __name__ == "__main__":
    main()
