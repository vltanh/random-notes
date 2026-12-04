"""Independent synthetic checks for fixed-anchor testing and collision symmetry."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from anchor_quartets import Round, anchored_decode, canonical_split, check_round, test_consistency  # noqa: E402


def insert(graph, a, b, leaf, node):
    result = {v: set(neighbors) for v, neighbors in graph.items()}
    result[a].remove(b)
    result[b].remove(a)
    result[a].add(node)
    result[b].add(node)
    result[leaf] = {node}
    result[node] = {a, b, leaf}
    return result


def all_trees(n):
    def recurse(graph, leaf):
        if leaf == n:
            yield graph
        else:
            for a in graph:
                for b in graph[a]:
                    if a < b:
                        yield from recurse(insert(graph,a,b,leaf,-leaf), leaf+1)
    return recurse({0:{-1},1:{-1},2:{-1},-1:{0,1,2}}, 3)


def graph_oracle(graph, n):
    distances = {}
    for root in (leaf for leaf in range(n) if leaf in graph):
        visit = [(root, None, 0)]
        values = {}
        for v, parent, length in visit:
            values[v] = length
            visit.extend((w,v,length+1) for w in graph[v] if w != parent)
        distances[root] = values

    def oracle(quartet):
        a,b,c,d = quartet
        q = min(((a,b,c,d),(a,c,b,d),(a,d,b,c)),
                key=lambda p: distances[p[0]][p[1]] + distances[p[2]][p[3]])
        return canonical_split(*q)
    return oracle


def all_cache_checks():
    count = 0
    for n in (4,5,6,7):
        leaves = frozenset(range(n))
        for tree in all_trees(n):
            oracle = graph_oracle(tree,n)
            for r in leaves:
                others = sorted(leaves-{r})
                Ys = tuple(combinations(others,4))
                base = frozenset((r, *others[:3]))
                round_ = Round(base, Ys)
                chosen = round_.queries(r)
                assert len(chosen) == comb(len(round_.union())-1,3)+len(Ys)
                cache = {q: oracle(q) for q in chosen}
                assert check_round(r, round_, cache)
                count += 1

    # The BUILD verification rejects a missing compatibility invariant.
    tree = next(all_trees(6))
    oracle = graph_oracle(tree,6)
    anchored = {(0,*t):oracle((0,*t)) for t in combinations(range(1,6),3)}
    rejected = 0
    for key, correct in anchored.items():
        a,b,c,d = key
        alternatives = (canonical_split(a,b,c,d),canonical_split(a,c,b,d),
                        canonical_split(a,d,b,c))
        for wrong in alternatives:
            if correct != wrong:
                bad = dict(anchored)
                bad[key] = wrong
                rejected += anchored_decode(range(6),0,bad) is None
    assert rejected > 0
    accepted, queries = test_consistency(range(6),oracle,.5, seed=1)
    assert accepted and queries <= comb(5,3)+4
    return count


def conditional_pair_checks():
    n, s, r = 7, 4, 0
    buckets = defaultdict(Counter)
    cases = 0
    X = frozenset(range(n))
    for base in combinations(range(1,n),s-1):
        S = frozenset((r,*base))
        for Y1 in combinations(X,4):
            for Y2 in combinations(X,4):
                U = S.union(Y1,Y2)
                for x,y in combinations(sorted(set(Y1)-S),2):
                    W = S|{x,y}
                    buckets[U,W][frozenset({x,y})] += 1
                    cases += 1
    for (_,W), counts in buckets.items():
        assert len(counts) == comb(s+1,2)
        assert set().union(*counts) == W-{r}
        assert len(set(counts.values())) == 1
    return cases, len(buckets)


def prune(graph, leaves):
    kept = {v:set(edges) for v,edges in graph.items()}
    while True:
        vertex = next((v for v in kept if v not in leaves and len(kept[v]) <= 2), None)
        if vertex is None:
            return kept
        neighbors = kept.pop(vertex)
        for w in neighbors:
            kept[w].remove(vertex)
        if len(neighbors) == 2:
            a,b = neighbors
            kept[a].add(b)
            kept[b].add(a)


def attachment_collisions():
    count = 0
    n = 6
    leaves = frozenset(range(n))
    for graph in all_trees(n):
        oracle = graph_oracle(graph,n)
        marked = {r:0 for r in leaves}
        for x,y in combinations(leaves,2):
            kept = leaves-{x,y}
            base = prune(graph,kept)
            edges = [tuple(sorted((a,b))) for a in base for b in base[a] if a<b]
            node = min(base)-1
            edges_found = []
            for added in (x,y):
                restrictions = tuple(combinations(sorted(kept|{added}),4))
                matches = []
                for a,b in edges:
                    candidate = graph_oracle(insert(base,a,b,added,node),n)
                    if all(candidate(q) == oracle(q) for q in restrictions):
                        matches.append((a,b))
                assert len(matches) == 1
                edges_found.extend(matches)
            u, = graph[x]
            v, = graph[y]
            assert (edges_found[0] == edges_found[1]) == (u == v or v in graph[u])
            if u == v or v in graph[u]:
                for r in kept:
                    marked[r] += 1
            count += 1
        assert max(marked.values()) <= 2*(n-1)
    return count


if __name__ == '__main__':
    cases,buckets = conditional_pair_checks()
    print(f'PASS: {all_cache_checks()} clean anchored caches, {attachment_collisions()} '
          f'collision geometries, {cases} conditioned sample outcomes across {buckets} cells')
