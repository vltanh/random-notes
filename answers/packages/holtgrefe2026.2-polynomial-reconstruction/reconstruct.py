"""Reconstruct semi-directed bloblets by insertion and assemble a given tree of blobs."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations, product
from pathlib import Path
import json


def edge(a, b, directed=False):
    if directed or a < b:
        return a, b, directed
    return b, a, directed


def neighbors(edges):
    graph = defaultdict(list)
    for e in edges:
        a, b, _ = e
        graph[a].append((b, e))
        graph[b].append((a, e))
    return graph


def components_and_links(edges):
    graph = neighbors(edges)
    entered, low, links = {}, {}, set()

    def dfs(vertex, parent_edge=None):
        entered[vertex] = low[vertex] = len(entered)
        for other, e in graph[vertex]:
            if e == parent_edge:
                continue
            if other not in entered:
                dfs(other, e)
                if low[other] > entered[vertex]:
                    links.add(e)
                low[vertex] = min(low[vertex], low[other])
            else:
                low[vertex] = min(low[vertex], entered[other])

    for vertex in graph:
        if vertex not in entered:
            dfs(vertex)

    groups = []
    unused = set(graph)
    while unused:
        head = unused.pop()
        group = {head}
        stack = [head]
        while stack:
            vertex = stack.pop()
            for other, e in graph[vertex]:
                if other in unused and e not in links:
                    group.add(other)
                    unused.remove(other)
                    stack.append(other)
        boundary = [e for vertex in group for other, e in graph[vertex] if other not in group]
        groups.append((group, boundary))
    return groups, links


def simplify(edges, leaf_vertices):
    edges = set(edges)
    while True:
        # After parallel arcs coalesce, the surviving link is undirected:
        # its old head is no longer a reticulation and can be suppressed.
        indegree = Counter(b for _, b, directed in edges if directed)
        edges = {edge(a, b, directed and indegree[b] == 2) for a, b, directed in edges}
        graph = neighbors(edges)
        removable = None
        for vertex, incidents in graph.items():
            if vertex in leaf_vertices or len(incidents) != 2:
                continue
            (a, first), (b, second) = incidents
            direction1 = 0 if not first[2] else (1 if first[0] == a else -1)
            direction2 = 0 if not second[2] else (1 if second[0] == vertex else -1)
            if direction1 * direction2 == -1:
                continue
            removable = vertex, a, b, first, second, direction1 + direction2
            break
        if removable is not None:
            _, a, b, first, second, direction = removable
            edges.difference_update((first, second))
            if a != b:
                edges.add(edge(b, a, True) if direction < 0 else edge(a, b, direction > 0))
            continue
        groups, _ = components_and_links(edges)
        blob = next((group for group, boundary in groups if len(group) > 1 and len(boundary) == 2), None)
        if blob is None:
            return frozenset(edges)
        target = min(blob)
        edges = {edge(target if a in blob else a, target if b in blob else b, d)
                 for a, b, d in edges if not (a in blob and b in blob)}


@dataclass(frozen=True)
class Network:
    leaves: dict
    edges: frozenset

    @classmethod
    def load(cls, block):
        return cls(block["leaves"],
                   frozenset(edge(a, b, directed) for a, b, directed in block["edges"]))

    def dump(self):
        return {"leaves": self.leaves, "edges": sorted(self.edges)}

    def reticulation_count(self):
        indegree = Counter(b for _, b, directed in self.edges if directed)
        return sum(value >= 2 for value in indegree.values())

    def restricted(self, labels):
        kept = {name: self.leaves[name] for name in labels}
        graph = neighbors(self.edges)
        summed = set()

        def collect(current, target, seen, path, descended):
            if current == target:
                summed.update(path)
                return
            for other, e in graph[current]:
                if other in seen:
                    continue
                is_forward = e[2] and e[0] == current
                is_backward = e[2] and e[0] == other
                if is_backward and descended:
                    continue
                seen.add(other)
                path.append(e)
                collect(other, target, seen, path, descended or is_forward)
                path.pop()
                seen.remove(other)

        for a, b in combinations(kept.values(), 2):
            collect(a, b, {a}, [], False)
        return Network(kept, simplify(summed, set(kept.values())))

    def insert(self, at, label):
        a, b, directed = at
        new = max(max(x, y) for x, y, _ in self.edges) + 1
        result = self.edges - {at} | {edge(a, new), edge(new, b, directed), edge(new, new + 1)}
        return Network(self.leaves | {label: new + 1}, frozenset(result))

    def signature(self):
        """Canonicalize a bounded-size k-net, refining labeled vertex colors first."""
        graph = neighbors(self.edges)
        names = {vertex: label for label, vertex in self.leaves.items()}
        states = {v: (0, names[v]) if v in names else (1, "") for v in graph}

        def colors(values):
            ids = {value: i for i, value in enumerate(sorted(set(values.values())))}
            return {v: ids[code] for v, code in values.items()}

        partition = colors(states)
        while True:
            refined = {v: (c, tuple(sorted(
                ((0 if not e[2] else 1 if e[0] == v else 2), partition[w])
                for w, e in graph[v]))) for v, c in partition.items()}
            update = colors(refined)
            if update == partition:
                break
            partition = update
        groups = defaultdict(list)
        for v, c in partition.items():
            groups[c].append(v)

        def encode(order):
            renaming = {v: i for i, v in enumerate(v for part in order for v in part)}
            return tuple(sorted(edge(renaming[a], renaming[b], d) for a, b, d in self.edges))

        ordered_groups = [groups[k] for k in sorted(groups)]
        return tuple(sorted(self.leaves)), min(encode(order) for order in product(*map(permutations, ordered_groups)))


class Query:
    def __init__(self, taxa, size, oracle):
        self.taxa = tuple(sorted(taxa))
        self.size = min(size, len(self.taxa))
        self.oracle = oracle
        self.cache = {}
        self.simulations = 0

    def __call__(self, leaves):
        needed = frozenset(leaves)
        if len(needed) < self.size:
            additional = (x for x in self.taxa if x not in needed)
            whole = needed | {next(additional) for _ in range(self.size - len(needed))}
        else:
            whole = needed
        if whole not in self.cache:
            self.cache[whole] = self.oracle(whole)
        known = self.cache[whole]
        return known if needed == whole else known.restricted(needed)

    def candidate_signature(self, graph, labels):
        self.simulations += 1
        return graph.restricted(labels).signature()


def reconstruct_simple(labels, query, size):
    labels = tuple(sorted(labels))
    if len(labels) <= size:
        return query(labels)
    if size == 4:
        anchor, *other_labels = labels
        triples = ((anchor, *pair) for pair in combinations(other_labels, 2))
    else:
        triples = combinations(labels, 3)
    seed = max((query(triple) for triple in triples),
               key=Network.reticulation_count)
    prefix = set(seed.leaves)
    known = seed
    for label in labels:
        if label in prefix:
            continue
        prefix.add(label)
        if len(prefix) < size:
            known = query(prefix)
            continue
        choices = [known.insert(e, label) for e in sorted(known.edges)]
        others = tuple(sorted(prefix - {label}))
        while len(choices) >= 2:
            a, b = choices.pop(), choices.pop()
            for sample in combinations(others, size - 1):
                request = sample + (label,)
                expected_a = query.candidate_signature(a, request)
                expected_b = query.candidate_signature(b, request)
                if expected_a != expected_b:
                    actual = query(request).signature()
                    if expected_a == actual:
                        choices.append(a)
                    if expected_b == actual:
                        choices.append(b)
                    break
            else:
                choices.append(a)
        if not choices:
            raise ValueError("The query answers are incompatible with the promised class")
        known = choices[0]
    return known


def reconstruct_from_blob_tree(tree, query, size):
    """Use the published tree-of-blobs stage, then replace each internal vertex."""
    if len(tree.leaves) <= size:
        return query(tree.leaves)
    graph = neighbors(tree.edges)
    leaf_at = {vertex: label for label, vertex in tree.leaves.items()}
    vertex_for = {label: i for i, label in enumerate(sorted(tree.leaves))}
    used = len(vertex_for)
    attachments = {}
    result = set()

    def representative(start, parent):
        if start in leaf_at:
            return leaf_at[start]
        choices = (representative(w, start) for w, _ in graph[start] if w != parent)
        return min(choices)

    for vertex in graph:
        if vertex in leaf_at:
            label = leaf_at[vertex]
            for target, _ in graph[vertex]:
                attachments[vertex, target] = vertex_for[label]
            continue
        branches = {representative(target, vertex): target for target, _ in graph[vertex]}
        piece = reconstruct_simple(branches, query, size)
        interior = set(neighbors(piece.edges)) - set(piece.leaves.values())
        mapping = {v: used + i for i, v in enumerate(sorted(interior))}
        used += len(interior)
        for a, b, d in piece.edges:
            if a in interior and b in interior:
                result.add(edge(mapping[a], mapping[b], d))
        for label, leaf in piece.leaves.items():
            (port, section), = neighbors(piece.edges)[leaf]
            if section[2]:
                raise ValueError("A piece has a directed pendant bridge")
            attachments[vertex, branches[label]] = mapping[port]

    for a, b, _ in tree.edges:
        result.add(edge(attachments[a, b], attachments[b, a]))
    return Network(vertex_for, frozenset(result))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.case.read_text())
        level = data["level"]
        if level not in (2, 3):
            raise ValueError("The executable supports levels two and three")
        size = level + 2
        if "source" in data:
            source = Network.load(data["source"])
            lookup = source.restricted
            taxa = source.leaves
        else:
            records = [Network.load(row) for row in data["oracle_records"]]
            by_keys = {frozenset(row.leaves): row for row in records}
            lookup = by_keys.__getitem__
            taxa = data["taxa"]
        query = Query(taxa, size, lookup)
        tree = (reconstruct_from_blob_tree(Network.load(data["blob_tree"]), query, size)
                if "blob_tree" in data else reconstruct_simple(taxa, query, size))
    except (ValueError, OSError, KeyError) as exc:
        parser.error(str(exc))
    print(json.dumps({"network": tree.dump(), "queries": len(query.cache),
                      "simulated_subnetworks": query.simulations}, indent=2))


if __name__ == "__main__":
    main()
