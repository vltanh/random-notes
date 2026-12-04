"""Exact LCA constraint realization on multifurcating rooted phylogenetic trees."""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path


def as_pair(n, pair):
    a, b = pair
    if any(type(x) is not int or not 0 <= x < n for x in (a, b)):
        raise ValueError('pair entries must be in range(taxa)')
    return min(a, b), max(a, b)


def strongly_connected(rows):
    forward = defaultdict(list)
    reverse = defaultdict(list)
    for p, q in rows:
        forward[p].append(q)
        reverse[q].append(p)
        forward.setdefault(q, [])
        reverse.setdefault(p, [])
    visited = set()
    finish = []
    for start in forward:
        if start in visited:
            continue
        visited.add(start)
        stack = [(start, iter(forward[start]))]
        while stack:
            v, neighbors = stack[-1]
            w = next(neighbors, None)
            if w is None:
                finish.append(v)
                stack.pop()
            elif w not in visited:
                visited.add(w)
                stack.append((w, iter(forward[w])))
    components = {}
    for start in reversed(finish):
        if start in components:
            continue
        components[start] = start
        stack = [start]
        while stack:
            for w in reverse[stack.pop()]:
                if w not in components:
                    components[w] = start
                    stack.append(w)
    return components


def prepare(n, required, forbidden, *, forbidden_mode='strict', strict_required=False):
    if type(n) is not int or n < 1:
        raise ValueError('taxa must be a positive integer')
    if forbidden_mode not in ('strict', 'strict-lca', 'weak'):
        raise ValueError('forbidden_mode must be strict, strict-lca or weak')
    required = [(as_pair(n, p), as_pair(n, q)) for p, q in required]
    forbidden = [(as_pair(n, p), as_pair(n, q)) for p, q in forbidden]
    component = strongly_connected(required)
    output = [('lt' if strict_required or component[p] != component[q] else 'eq', p, q)
              for p, q in required]
    output += [('not_le' if forbidden_mode == 'weak' else 'not_lt', p, q)
               for p, q in forbidden]
    return output


def finest_partition(labels, rows):
    """Compute the least merging closure of the root partition rules."""
    component = {x: x for x in labels}
    group = {x: [x] for x in labels}
    watchers = defaultdict(list)
    queue = deque()
    fired = set()
    next_watch = 0

    def merge(endpoints):
        queue.extend((endpoints[0], x) for x in endpoints[1:])

    def watch(pair, endpoints):
        nonlocal next_watch
        x, y = pair
        if x == y:
            merge(endpoints)
            return
        watchers[x].append((y, next_watch, endpoints))
        watchers[y].append((x, next_watch, endpoints))
        next_watch += 1

    for mode, p, q in rows:
        if mode == 'lt':
            merge(p)
            watch(q, p + q)
        elif mode == 'eq':
            watch(p, p + q)
            watch(q, p + q)
        elif mode == 'not_lt':
            watch(p, q)
        else:
            assert mode == 'not_le'
            merge(q)

    while queue:
        x, y = queue.popleft()
        a, b = component[x], component[y]
        if a == b:
            continue
        if len(group[a]) < len(group[b]):
            a, b = b, a
        moved = group.pop(b)
        for leaf in moved:
            component[leaf] = a
        group[a].extend(moved)
        for leaf in moved:
            for other, i, endpoints in watchers[leaf]:
                if component[other] == a and i not in fired:
                    fired.add(i)
                    merge(endpoints)
    return group, component


def solve_modes(n, rows):
    """Build an exact leaf-labelled tree from already classified comparisons."""
    rows = tuple(rows)
    graph = {i: [] for i in range(n)}
    next_internal = -1
    pending = [(list(range(n)), rows, None)]
    while pending:
        labels, required_here, parent = pending.pop()
        if len(labels) == 1:
            if any(mode in ('lt', 'not_le') for mode, _, _ in required_here):
                return None
            if parent is not None:
                graph[parent].append(labels[0])
            continue
        group, component = finest_partition(labels, required_here)
        if len(group) == 1:
            return None
        current = next_internal
        next_internal -= 1
        graph[current] = []
        if parent is not None:
            graph[parent].append(current)
        nested = defaultdict(list)
        for row in required_here:
            _, (a, b), (c, d) = row
            if component[a] == component[b] == component[c] == component[d]:
                nested[component[a]].append(row)
        for leader, block in sorted(group.items(), key=lambda item: min(item[1]), reverse=True):
            pending.append((block, nested[leader], current))
    return graph


def realize(n, required, forbidden, *, forbidden_mode='strict', strict_required=False):
    rows = prepare(n, required, forbidden, forbidden_mode=forbidden_mode,
                   strict_required=strict_required)
    return solve_modes(n, rows)


def forced(n, required, forbidden, p, q, *, forbidden_mode='strict',
           strict_required=False, weak=True):
    """Test a specified forced comparison in the multifurcating tree class.

    Raises ValueError if the original input is already infeasible.
    """
    p, q = as_pair(n, p), as_pair(n, q)
    rows = prepare(n, required, forbidden, forbidden_mode=forbidden_mode,
                   strict_required=strict_required)
    if solve_modes(n, rows) is None:
        raise ValueError('closure query requires a realizable input')
    return solve_modes(n, rows + [('not_le' if weak else 'not_lt', p, q)]) is None


def equality_reduction(nvars, clauses):
    """Encode positive exact-one SAT by the source's equality-only required R."""
    clauses = tuple(tuple(clause) for clause in clauses)
    if any(len(clause) not in (3, 4) or not all(0 <= x < nvars for x in clause)
           for clause in clauses):
        raise ValueError('use clauses of three or four variables in range(nvars)')
    false = nvars + sum(len(clause) - 2 for clause in clauses)
    true = false + 1
    variables = true + 1
    anchor = (3 * false, 3 * true)
    required = set()

    def equal(p, q):
        p, q = tuple(sorted(p)), tuple(sorted(q))
        required.add((p, q))
        required.add((q, p))

    for x in range(variables):
        equal((3 * x, 3 * x + 2), anchor)
        equal((3 * x + 1, 3 * x + 2), anchor)
    z = nvars
    for a, b, c, *extra in clauses:
        equal((3 * a, 3 * b + 1), (3 * z, 3 * false + 1))
        if extra:
            d, = extra
            equal((3 * c, 3 * d + 1), (3 * (z + 1), 3 * false + 1))
            equal((3 * z, 3 * (z + 1) + 1), (3 * true, 3 * false + 1))
            z += 2
        else:
            equal((3 * z, 3 * c + 1), (3 * true, 3 * false + 1))
            z += 1
    return 3 * variables, sorted(required)


def closure_reduction(nvars, clauses):
    """Produce a feasible anchored equality input with weak and strict queries."""
    augmented = [(*clause, nvars) for clause in clauses]
    if any(len(clause) != 4 for clause in augmented):
        raise ValueError('use clauses of three variables')
    n, required = equality_reduction(nvars + 1, augmented)
    true = n // 3 - 1
    false = true - 1
    u = (3 * false, 3 * true)
    p0 = (3 * nvars, 3 * false + 1)
    p1 = (3 * nvars, 3 * true + 1)
    return n, sorted(set(required) | {(p0, p0), (p1, p1)}), (u, p0), (p1, u)


def lane_tree(values):
    """Construct the binary lane witness from original and auxiliary bits."""
    values = [*values, 0, 1]
    if any(x not in (0, 1) for x in values):
        raise ValueError('values must be Boolean')
    graph = {x: [] for x in range(3 * len(values))}
    lanes = [[[], []], [[], []]]
    for x, value in enumerate(values):
        lanes[value][0].append(3 * x)
        lanes[value][1].append(3 * x + 1)
        lanes[1 - value][0].append(3 * x + 2)

    def fork(a, b):
        v = min(graph) - 1
        graph[v] = [a, b]
        return v

    def lane(labels):
        root = labels[0]
        for leaf in labels[1:]:
            root = fork(root, leaf)
        return root

    sides = [fork(lane(first), lane(second)) for first, second in lanes]
    fork(*sides)
    return graph


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--only-strict-required', action='store_true')
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    answer = realize(data['taxa'], data.get('required', ()), data.get('forbidden', ()),
                     forbidden_mode=data.get('forbidden_mode', 'strict'),
                     strict_required=args.only_strict_required)
    print(json.dumps({'realizable': answer is not None, 'children': answer}))
