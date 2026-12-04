"""Exact rooted-triple image recognition for binary near-free normal networks."""
from collections import deque
from itertools import combinations, permutations
from math import comb


class NonImage(ValueError):
    """The input cannot be the whole displayed rooted-triple set."""


def triple(a, b, c):
    return (min(a, b), max(a, b), c)


def parents_of(graph):
    parents = {v: set() for v in graph}
    for v, children in graph.items():
        for w in children:
            parents[w].add(v)
    return parents


def topological(graph, parents):
    degree = {v: len(ps) for v, ps in parents.items()}
    ready = deque(v for v in graph if degree[v] == 0)
    order = []
    while ready:
        v = ready.popleft()
        order.append(v)
        for child in graph[v]:
            degree[child] -= 1
            if degree[child] == 0:
                ready.append(child)
    if len(order) != len(graph):
        raise NonImage("directed cycle")
    return order


def visibility_sets(graph):
    parents = parents_of(graph)
    dominators = {}
    for v in topological(graph, parents):
        if not parents[v]:
            dominators[v] = {v}
        else:
            dominators[v] = set.intersection(*(dominators[p] for p in parents[v])) | {v}
    visible = {v: set() for v in graph}
    for leaf in (v for v in graph if not graph[v]):
        for v in dominators[leaf]:
            visible[v].add(leaf)
    return visible


def validate_class(graph, taxa):
    """Check binary, tree-child, shortcut-free and near-reticulation-free."""
    parents = parents_of(graph)
    order = topological(graph, parents)
    roots = [v for v in graph if not parents[v]]
    if len(roots) != 1:
        raise NonImage("expected one root")
    root, = roots
    if len(taxa) == 1 and set(graph) == taxa and not graph[root]:
        return
    if {v for v in graph if not graph[v]} != taxa or len(graph[root]) != 2:
        raise NonImage("leaf set or root degree")
    kind = {}
    for v in graph:
        indegree, outdegree = len(parents[v]), len(graph[v])
        if v == root:
            kind[v] = 'root'
        elif (indegree, outdegree) in {(1, 0), (1, 2), (2, 1)}:
            kind[v] = {(1, 0): 'leaf', (1, 2): 'tree', (2, 1): 'reticulation'}[indegree, outdegree]
        else:
            raise NonImage("nonbinary vertex")
    reach = {}
    for v in reversed(order):
        reach[v] = set(graph[v]).union(*(reach[w] for w in graph[v]))
        children = [kind[w] for w in graph[v]]
        if children and all(c == 'reticulation' for c in children):
            raise NonImage("not tree-child")
    for v in graph:
        if kind[v] == 'reticulation':
            u, w = parents[v]
            if u in reach[w] or w in reach[u]:
                raise NonImage("shortcut")
        retic_child = any(kind[w] == 'reticulation' for w in graph[v])
        tree_parent_of_retic = any(
            kind[w] == 'tree' and any(kind[z] == 'reticulation' for z in graph[w])
            for w in graph[v]
        )
        if kind[v] == 'tree' and retic_child and tree_parent_of_retic:
            raise NonImage("near-sibling reticulations")
        if kind[v] == 'reticulation' and tree_parent_of_retic:
            raise NonImage("near-stack reticulations")


def displayed_triples(graph):
    """Enumerate embedded rooted triples by a two- and three-head topological sweep."""
    order = topological(graph, parents_of(graph))
    rank = {node: i for i, node in enumerate(order)}
    todo = deque()
    visited = set()

    def extend(state):
        if len(set(state)) == len(state) and state not in visited:
            visited.add(state)
            todo.append(state)

    # The first head is the outgroup throughout. A state of size two
    # has not yet created the two cherry paths.
    for u in graph:
        children = tuple(graph[u])
        if len(children) == 2:
            extend(children)
            extend(tuple(reversed(children)))

    result = set()
    while todo:
        heads = todo.popleft()
        before_fork = len(heads) == 2
        active = [i for i, v in enumerate(heads) if graph[v]]
        if before_fork and not graph[heads[1]]:
            continue
        if not active:
            z, x, y = heads
            result.add(triple(x, y, z))
            continue
        index = min(active, key=lambda i: rank[heads[i]])
        children = tuple(graph[heads[index]])
        for child in children:
            extend((*heads[:index], child, *heads[index+1:]))
        if before_fork and index == 1 and len(children) == 2:
            extend((heads[0], *children))
    return result


def candidate_set(R, taxa, a, b, seed):
    W = {seed} | {x for x in taxa-{a,b,seed} if triple(b,seed,x) not in R}
    outside = taxa - W - {a,b}
    if any(triple(a,c,b) in R for c in W):
        return None
    if any(triple(b,c,x) not in R for c in W for x in outside|{a}):
        return None
    if any(triple(b,c,d) in R for c,d in permutations(W,2)):
        return None
    if any((triple(c,x,a) in R) != (triple(b,x,a) in R) for c in W for x in outside):
        return None
    for x,y in permutations(outside,2):
        if triple(b,x,y) in R and triple(a,x,y) not in R:
            if any(triple(c,x,y) not in R for c in W):
                return None
    for c in W:
        if all(triple(a,c,x) in R for x in outside):
            if any(triple(a,x,c) in R or triple(a,x,b) in R for x in outside):
                return None
    return W


def choose_reduction(R, taxa):
    for a,b in combinations(sorted(taxa),2):
        if all(triple(a,b,x) in R and triple(a,x,b) not in R and triple(b,x,a) not in R
               for x in taxa-{a,b}):
            return a,b,None
    for a,b in permutations(sorted(taxa),2):
        outside = taxa-{a,b}
        if all(triple(a,b,x) in R for x in outside):
            for seed in sorted(outside):
                W = candidate_set(R,taxa,a,b,seed)
                if W is not None:
                    return a,b,W
    raise NonImage("no ordinary or reticulated cherry certificate")


def lift(graph, a, b, donor=None):
    """Reverse a cherry deletion. With donor (u,v), add a reticulation at b."""
    result = {v:set(children) for v,children in graph.items()}
    parents = parents_of(result)
    parent_a, = parents[a]
    inner = min(*result, b)-1
    result[parent_a].remove(a)
    result[parent_a].add(inner)
    result[b] = set()
    if donor is None:
        result[inner] = {a,b}
    else:
        u,v = donor
        if (parent_a,a) == (u,v):
            raise NonImage("the two lift edges coincide")
        result[u].remove(v)
        result[u].add(inner-1)
        result[inner] = {a,inner-2}
        result[inner-1] = {v,inner-2}
        result[inner-2] = {b}
    return result


def recognize(taxa, rows):
    """Return the unique labelled realization, or raise NonImage.

    Use distinct nonnegative integer taxon labels. Triples are (x,y,z) for xy|z.
    """
    taxa = frozenset(taxa)
    rows = tuple(rows)
    if not taxa or any(x < 0 for x in taxa):
        raise ValueError("use a nonempty set of nonnegative integer labels")
    if any(len({a,b,c}) != 3 or not {a,b,c} <= taxa for a,b,c in rows):
        raise NonImage("foreign or repeated taxon in a triple")
    R = {triple(a,b,c) for a,b,c in rows}
    if len({frozenset(row) for row in R}) != comb(len(taxa), 3):
        raise NonImage("a three-set has no specified triple")
    steps = []
    reduced_taxa = set(taxa)
    while len(reduced_taxa) > 2:
        a,b,W = choose_reduction(R,reduced_taxa)
        lost = {row for row in R if b in row}
        steps.append((a,b,W,lost))
        R -= lost
        reduced_taxa.remove(b)

    if len(reduced_taxa) == 1:
        a, = reduced_taxa
        graph = {a:set()}
    else:
        graph = {-1:set(reduced_taxa), **{x:set() for x in reduced_taxa}}
    for a,b,W,lost in reversed(steps):
        donor = None
        if W is not None:
            parents = parents_of(graph)
            matches = [v for v,visibility in visibility_sets(graph).items() if visibility == W]
            if len(matches) != 1 or len(parents[matches[0]]) != 1:
                raise NonImage("visibility set has no unique nonreticulate child")
            child, = matches
            parent, = parents[child]
            donor = (parent,child)
        graph = lift(graph,a,b,donor)
        reduced_taxa.add(b)
        validate_class(graph,reduced_taxa)
        if {row for row in displayed_triples(graph) if b in row} != lost:
            raise NonImage("a restored b-containing row differs")
    return graph
