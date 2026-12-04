"""Compare encoded reductions to direct graph operations on synthetic orchards."""

from functools import lru_cache
from itertools import permutations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from encoding import Move, Representation, decode, encode, parents, reinstate


def direct(graph, b, a):
    g = {v: set(children) for v, children in graph.items()}
    incoming = parents(g)
    pa, = incoming[a]
    pb, = incoming[b]
    if pa == pb:
        g[pa].remove(b)
        del g[b]
        suppressed = [pa]
    elif pb in g[pa] and len(incoming[pb]) >= 2 and len(incoming[pa]) <= 1:
        g[pa].remove(pb)
        suppressed = [pa, pb]
    else:
        return None
    for v in suppressed:
        incoming = parents(g)
        if len(g[v]) == 1 and len(incoming[v]) <= 1:
            child, = g.pop(v)
            for u in incoming[v]:
                g[u].remove(v)
                g[u].add(child)
    return {v: tuple(children) for v, children in g.items()}


def isomorphic(first, second, labels):
    def signatures(graph):
        incoming = parents(graph)

        @lru_cache(None)
        def sig(v):
            if v in labels:
                return (v,)
            return (len(incoming[v]), tuple(sorted((sig(u) for u in graph[v]), key=repr)))

        return {v: sig(v) for v in graph}

    a, b = signatures(first), signatures(second)
    candidates = {v: [w for w in b if a[v] == b[w]] for v in a}
    queue = sorted(first, key=lambda v: len(candidates[v]))

    def search(mapping, visited, i):
        if i == len(queue):
            return len(visited) == len(second)
        v = queue[i]
        for w in candidates[v]:
            if w in visited:
                continue
            if any((x in first[v]) != (y in second[w]) or
                   (v in first[x]) != (w in second[y]) for x, y in mapping.items()):
                continue
            mapping[v] = w
            if search(mapping, visited | {w}, i + 1):
                return True
            del mapping[v]
        return False

    return search({}, set(), 0)


def fixture(rng):
    graph = {"a": ()}
    labels = ["a"]
    for _ in range(rng.randint(5, 28)):
        incoming = parents(graph)
        root, = (v for v, inc in incoming.items() if not inc)
        a = rng.choice(labels)
        arity = len(graph[root])
        if len(labels) < 2 or (len(labels) < 11 and rng.randrange(3) == 0):
            b = chr(97 + len(labels))
            move = Move(b, a, a in graph[root] and rng.randrange(2) == 0, arity + 1, 0)
            labels.append(b)
        else:
            b = rng.choice([leaf for leaf in labels if leaf != a])
            rb, = incoming[b]
            extend = len(incoming[rb]) >= 2 and rng.randrange(2) == 0
            root_tail = a in graph[root] and rng.randrange(2) == 0
            if (not extend and rb == root) or (extend and rb in graph[root]):
                root_tail = False
            move = Move(b, a, root_tail, arity + int(root_tail),
                        len(incoming[rb]) + 1 if extend else 2)
        graph = reinstate(graph, move)
    return graph, tuple(labels)


def unchanged_cardona_collision():
    # The within-orchard collision from the companion ordinary-mu draft.
    common = {
        "root": ("sL", "sR"), "sL": ("u", "sAC"), "sR": ("pXY", "sXY"),
        "sAC": ("pA", "pC"), "sXY": ("pX", "pY"),
        "pA": ("d", "A"), "pC": ("e", "C"), "pXY": ("X", "Y"),
        "pX": ("f", "X"), "pY": ("g", "Y"), "X": ("x",), "Y": ("y",),
        "x": ("A", "B"), "y": ("B", "C"), "A": ("a",), "B": ("b",), "C": ("c",),
        **{name: () for name in "abcdefg"},
    }
    left, right = {**common, "u": ("X", "C")}, {**common, "u": ("A", "Y")}
    labels = tuple("abcdefg")

    def cardona(graph):
        incoming = parents(graph)

        @lru_cache(None)
        def paths(v):
            if v in labels:
                return tuple(int(v == a) for a in labels) + (0,)
            children = tuple(map(sum, zip(*(paths(u) for u in graph[v]))))
            return children[:-1] + (children[-1] + int(len(incoming[v]) >= 2),)

        return sorted(paths(v) for v, inc in incoming.items() if len(inc) == 1)

    assert cardona({**left, "stem": ("root",)}) == cardona({**right, "stem": ("root",)})
    assert encode(left, labels) != encode(right, labels)
    assert not isomorphic(left, right, labels)


def main():
    unchanged_cardona_collision()
    rng = Random(84195)
    attempts = 0
    cases = {}
    stacks = 0
    multifurcating = 0
    for _ in range(500):
        graph, labels = fixture(rng)
        incoming = parents(graph)
        stacks += any(len(incoming[v]) > 1 and len(incoming[child]) > 1
                      for v, children in graph.items() for child in children)
        root, = (v for v in graph if not incoming[v])
        multifurcating += len(graph[root]) > 2
        rows = encode(graph, labels)
        state = Representation(rows, labels)
        assert isomorphic(graph, decode(rows, labels), labels)
        for b, a in permutations(labels, 2):
            actual = direct(graph, b, a)
            step = state.locate(b, a)
            assert (actual is not None) == (step is not None), (graph, a, b)
            attempts += 1
            if step is not None:
                move = step[0]
                key = ("root" if move.root_tail else "binary", min(3, move.degree))
                cases[key] = cases.get(key, 0) + 1
                reduced = state.reduce(step)
                assert reduced.rows == encode(actual, reduced.labels), (graph, a, b)
                assert isomorphic(graph, reinstate(actual, move), labels)
    for kind in ("root", "binary"):
        assert all(cases.get((kind, d), 0) > 0 for d in (0, 2, 3)), cases
    print("Unchanged Cardona collision verified under the tree-and-leaf-only readout")
    print(f"{attempts} pair recognition checks from 500 networks")
    print(f"{stacks} stack examples, {multifurcating} with multifurcating roots")
    print(f"{sum(cases.values())} exact row updates and inverse operations: {cases}")

if __name__ == "__main__":
    main()
