"""Exact hybrid counts for prescribed anchored LCA clusters."""


def row_ancestors(parents):
    result = {}
    for row in parents:
        current = row
        chain = set()
        while current is not None:
            if current in chain or current not in parents:
                raise ValueError("row parents must form a forest")
            chain.add(current)
            current = parents[current]
        result[row] = frozenset(chain)
    return result


def minimal_rows(members, ancestors):
    return members - {a for row in members for a in ancestors[row] - {row}}


def antichain_components(rows, signatures):
    adjacent = {row: set() for row in rows}
    for members in signatures:
        first = min(members)
        for row in members - {first}:
            adjacent[first].add(row)
            adjacent[row].add(first)
    groups = {}
    for row in sorted(adjacent):
        if row in groups:
            continue
        queue = [row]
        groups[row] = row
        for current in queue:
            for child in adjacent[current]:
                if child not in groups:
                    groups[child] = row
                    queue.append(child)
    return groups


def pair(a, b):
    return tuple(sorted({a, b}))


def anchored_network(parents, leaf_rows):
    """Construct an optimum and its exact strict LCA constraints.

    Each entry of leaf_rows is the full upward-closed set of prescribed
    rows containing that data leaf. Private anchor leaves are added here.
    """
    ancestors = row_ancestors(parents)
    root = ("root",)
    rows = {i: ("row", i) for i in parents}
    anchors = {i: (("anchor", i, "a"), ("anchor", i, "b")) for i in parents}
    memberships = {}
    for leaf, entries in leaf_rows.items():
        members = frozenset(entries)
        if not members <= parents.keys() or any(not ancestors[i] <= members for i in members):
            raise ValueError("data leaf memberships must be upward-closed sets of rows")
        memberships[("leaf", leaf)] = members
    for i, ab in anchors.items():
        for x in ab:
            memberships[x] = ancestors[i]
    if not memberships:
        raise ValueError("at least one leaf is required")

    by_signature = {members: minimal_rows(members, ancestors)
                    for members in set(memberships.values())}
    mixed = {members: mins for members, mins in by_signature.items() if len(mins) >= 2}
    edges = set()
    if all(parent is None for parent in parents.values()):
        components = antichain_components(parents, mixed)
        for i, representative in components.items():
            group_root = ("group", representative)
            edges.add((root, group_root))
            edges.add((group_root, rows[i]))
        counts = {}
        for members in mixed:
            group = components[min(members)]
            counts[group] = counts.get(group, 0) + 1
        optimal_level = max(counts.values(), default=0)
    else:
        for i, parent in parents.items():
            edges.add((root if parent is None else rows[parent], rows[i]))
        optimal_level = None

    hybrids = {members: ("hybrid", *sorted(members)) for members in mixed}
    for members, vertex in hybrids.items():
        edges.update((rows[i], vertex) for i in mixed[members])
    for leaf, members in memberships.items():
        mins = by_signature[members]
        if members in hybrids:
            source = hybrids[members]
        elif mins:
            source = rows[next(iter(mins))]
        else:
            source = root
        edges.add((source, leaf))

    relation = set()
    for i, (a, b) in anchors.items():
        label = pair(a, b)
        if parents[i] is not None:
            relation.add((label, pair(*anchors[parents[i]])))
        for x, members in memberships.items():
            if i in members:
                relation.add(((x,), label))
            else:
                relation.add((label, pair(a, x)))
    return {"root": root, "leaves": sorted(memberships), "edges": sorted(edges),
            "strict_lca_relation": sorted(relation), "minimum_hybrid_vertices": len(hybrids),
            "minimum_maximum_block_hybrids": optimal_level}
