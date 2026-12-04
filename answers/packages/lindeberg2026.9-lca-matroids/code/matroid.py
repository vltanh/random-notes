"""Classify the matroid property for relations realized by a finite DAG."""
from itertools import combinations


def descendants(arcs, root):
    seen = {root}
    queue = [root]
    for vertex in queue:
        for child in arcs[vertex]:
            if child not in seen:
                seen.add(child)
                queue.append(child)
    return seen


def dag_order(vertices, edges):
    """Return actual leaf-pair LCAs and the weak order on their labels."""
    vertices = tuple(vertices)
    edges = tuple(edges)
    children = {v: set() for v in vertices}
    for parent, child in edges:
        if parent == child:
            raise ValueError("a DAG cannot have loops")
        children[parent].add(child)
    below = {v: descendants(children, v) for v in children}
    if any(w in below[v] and v in below[w] for v, w in edges):
        raise ValueError("the input contains a directed cycle")

    leaves = sorted(v for v, adjacent in children.items() if not adjacent)
    symbols = [(v,) for v in leaves] + list(combinations(leaves, 2))
    lcas = {}
    for p in symbols:
        common = [v for v in vertices if all(x in below[v] for x in p)]
        # A unique minimal element of a finite poset lies below every element.
        for v in common:
            if all(v in below[w] for w in common):
                lcas[p] = v
                break
    order = {(p, q) for p in lcas for q in lcas if lcas[p] in below[lcas[q]]}
    return leaves, order


def blocked_pair(order):
    """Return a comparable pair of distinct two-leaf labels, if present."""
    return min(((p, q) for p, q in order
                if len(p) == 2 and len(q) == 2 and p != q), default=None)


def obstruction(p, q, equal):
    """Build two inclusion-minimal generators certifying the obstruction."""
    if p == q or len(p) != 2 or len(q) != 2:
        raise ValueError("expected distinct two-leaf labels")
    d_to_q = {((x,), q) for x in set(p) - set(q)}
    if equal:
        d_to_p = {((x,), p) for x in set(q) - set(p)}
        return {(p, q), (q, p)}, d_to_q | d_to_p
    return {(p, q)}, d_to_q | {((p[0],), p)}


def partition(ground):
    """Describe the matroid factors when the DAG has no obstruction."""
    columns = {}
    for p, q in ground:
        if len(q) == 1:
            if p != q:
                raise ValueError("only the leaf itself can be below a singleton")
            continue
        if len(p) == 2 and p != q:
            raise ValueError("distinct two-leaf labels are comparable")
        columns.setdefault(q, set()).add((p, q))

    forced, parallel = set(), []
    for q, column in sorted(columns.items()):
        extras = {(p, q) for p, _ in column if len(p) == 1 and p[0] not in q}
        if extras:
            forced.update(extras)
        else:
            parallel.append(column)
    used = forced | set().union(*parallel)
    return forced, parallel, set(ground) - used
