"""Check exact image recognition against enumeration of displayed switchings."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from triple_image import (  # noqa: E402
    NonImage, displayed_triples, lift, parents_of, recognize, triple, validate_class,
)


def switched_triples(graph):
    """Independent ordinary rooted tree checks using LCAs in each switching."""
    parents = parents_of(graph)
    leaves = sorted(v for v in graph if not graph[v])
    choices = {v: tuple(ps) for v,ps in parents.items() if len(ps) == 2}
    fixed = {v:next(iter(ps)) for v,ps in parents.items() if len(ps) == 1}
    result = set()
    for selection in product(*choices.values()):
        unique = fixed | dict(zip(choices, selection))
        backwards = {}
        depth = {}
        for x in leaves:
            chain = [x]
            while chain[-1] in unique:
                chain.append(unique[chain[-1]])
            backwards[x] = set(chain)
            depth.update({v:i for i,v in enumerate(reversed(chain))})
        lca_depth = {
            (a,b):max(depth[u] for u in backwards[a] & backwards[b])
            for a,b in combinations(leaves,2)
        }
        for a,b,c in combinations(leaves,3):
            x,y,z = max(((a,b,c),(a,c,b),(b,c,a)), key=lambda p: lca_depth[p[:2]])
            result.add(triple(x,y,z))
    return result


@lru_cache(maxsize=None)
def generated(taxa):
    """Generate all lifts by all deletion orders, retaining unique triple sets."""
    X = set(taxa)
    if len(X) == 2:
        root = {-1:X, **{a:set() for a in X}}
        return {frozenset():root}
    outputs = {}
    for b in X:
        rest = tuple(sorted(X-{b}))
        for lower in generated(rest).values():
            for a in rest:
                for donor in (None, *((u,v) for u in lower for v in lower[u])):
                    try:
                        upper = lift(lower, a, b, donor)
                        validate_class(upper,X)
                    except NonImage:
                        continue
                    rows = frozenset(switched_triples(upper))
                    assert displayed_triples(upper) == rows
                    outputs[rows] = upper
    return outputs


def exhaustive_image(size):
    taxa = tuple(range(size))
    images = generated(taxa)
    local = []
    for a,b,c in combinations(taxa,3):
        options = (triple(a,b,c),triple(a,c,b),triple(b,c,a))
        local.append([subset for r in range(1,4) for subset in combinations(options,r)])
    trials = 0
    for encoded in product(*local):
        R = frozenset(row for subset in encoded for row in subset)
        try:
            witness = recognize(taxa,R)
        except NonImage:
            assert R not in images
        else:
            assert R in images
            assert switched_triples(witness) == R
        trials += 1
    return len(images),trials


def ladder(k):
    # Two top-down tree spines with reticulation leaves at all levels.
    graph = {-1:{-2,-3}}
    for j in range(k):
        a,b = -2-3*j, -3-3*j
        hybrid = -4-3*j
        graph[hybrid] = {j}
        graph[j] = set()
        graph[a] = {hybrid,a-3 if j+1 < k else k}
        graph[b] = {hybrid,b-3 if j+1 < k else k+1}
    graph[k] = set()
    graph[k+1] = set()
    # Subdivision of each reticulation arc followed by a private leaf.
    incoming = [(v,w) for v in graph for w in graph[v] if w in range(-4,-4-3*k,-3)]
    for i,(u,v) in enumerate(incoming):
        node, leaf = min(graph)-1, k+2+i
        graph[u].remove(v)
        graph[u].add(node)
        graph[node] = {v,leaf}
        graph[leaf] = set()
    return graph


def larger_networks():
    rand = Random(82)
    checks = 0
    for k in range(1,6):
        graph = ladder(k)
        original = sorted(v for v in graph if not graph[v])
        scrambled = original.copy()
        rand.shuffle(scrambled)
        label = dict(zip(original,scrambled))
        permuted = {label.get(v,v):{label.get(w,w) for w in children}
                    for v,children in graph.items()}
        taxa = set(original)
        for candidate in (graph,permuted):
            validate_class(candidate,taxa)
            rows = switched_triples(candidate)
            assert displayed_triples(candidate) == rows
            actual = recognize(taxa,rows)
            assert switched_triples(actual) == rows
            checks += 1
    return checks


if __name__ == '__main__':
    image3, input3 = exhaustive_image(3)
    image4, input4 = exhaustive_image(4)
    size5 = generated(tuple(range(5)))
    for rows in size5:
        assert switched_triples(recognize(range(5),rows)) == rows
    print(f'PASS: {input3+input4} dense inputs through four leaves, '
          f'{image3+image4+len(size5)} realizable images through five leaves, '
          f'and {larger_networks()} padded ladders')
