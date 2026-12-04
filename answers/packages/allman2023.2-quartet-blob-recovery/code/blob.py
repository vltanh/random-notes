"""Recover a binary outer-labeled planar galled bloblet from exact quartets."""
from collections import deque
from dataclasses import dataclass
from functools import cmp_to_key
from itertools import chain, combinations, product
from math import comb


PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def split(a, b, c, d):
    return tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, d))))))


def quartet_bit(a, b, c, d):
    taxa = sorted((a, b, c, d))
    key = split(a, b, c, d)
    for i, ((u, v), (x, y)) in enumerate(PAIRINGS):
        if key == split(taxa[u], taxa[v], taxa[x], taxa[y]):
            return 1 << i
    raise ValueError("invalid quartet")


def missing(table, a, b, x, y):
    return 7 ^ table[tuple(sorted((a, b, x, y)))]


def circular_order(taxa, table):
    """Recover the order by sorting around a pair seen only in double quartets."""
    for a, b in combinations(taxa, 2):
        rest = [x for x in taxa if x != a and x != b]
        if any(missing(table, a, b, x, y) not in (1, 2, 4) for x, y in combinations(rest, 2)):
            continue
        pivot = rest[0]
        first, second = [pivot], []
        for x in rest[1:]:
            arc = second if missing(table, a, b, pivot, x) == quartet_bit(a, b, pivot, x) else first
            arc.append(x)

        def compare(x, y):
            if x == y:
                return 0
            return -1 if missing(table, a, b, x, y) == quartet_bit(a, y, b, x) else 1

        first.sort(key=cmp_to_key(compare))
        second.sort(key=cmp_to_key(compare))
        if any(compare(x, y) != -1 for side in (first, second) for x, y in combinations(side, 2)):
            continue
        if any(missing(table, a, b, x, y) != quartet_bit(a, b, x, y) for x, y in product(first, second)):
            continue
        return (a, *first, b, *reversed(second))
    raise ValueError("no circular order supported by a double-quartet anchor pair")


def nontrivial(a, b, n):
    return 1 < abs(a-b) < n-1


def pair(a, b):
    return (a, b) if a < b else (b, a)


def present_splits(order, table):
    """Use the four leaves adjacent to each pair of circular gaps."""
    n = len(order)
    keys = set()
    for i, j in combinations(range(n), 2):
        if not nontrivial(i,j,n):
            continue
        a, b, c, d = order[i-1], order[i], order[j-1], order[j]
        if table[tuple(sorted((a,b,c,d)))] & quartet_bit(a,d,b,c):
            keys.add((i,j))
    return keys


def in_interval(x, start, end):
    return start <= x <= end if start <= end else (x >= start or x <= end)


@dataclass(frozen=True)
class Star:
    center: int
    start: int
    end: int

    def contains(self, key):
        a, b = key
        return ((a == self.center and in_interval(b, self.start, self.end)) or
                (b == self.center and in_interval(a, self.start, self.end)))


@dataclass(frozen=True)
class Blob:
    order: tuple
    hybrids: tuple
    chord: tuple = ()

    def fingerprint(self):
        """Gap-star description of the union of displayed tree splits."""
        n = len(self.order)
        if not self.chord:
            h, = self.hybrids
            return (Star(h,0,n-1), Star((h+1)%n,0,n-1)), ()
        u, v = self.chord
        h, k = self.hybrids
        first, second = (h,(h+1)%n), (k,(k+1)%n)
        stars = tuple(Star(g,u,v) for g in first) + tuple(Star(g,v,u) for g in second)
        cross = tuple(pair(a,b) for a,b in product(first,second) if nontrivial(a,b,n))
        return stars, cross


class Fingerprint:
    """O(1) exact matching for a cycle or a two-arc chord candidate."""

    def __init__(self, n, present):
        self.n = n
        self.present = present
        self.prefix = []
        self.all_prefix = []
        for x in range(n):
            targets, universe = [0], [0]
            for y in range(n):
                targets.append(targets[-1] + (pair(x,y) in present))
                universe.append(universe[-1] + nontrivial(x,y,n))
            self.prefix.append(targets)
            self.all_prefix.append(universe)

    def row_count(self, rows, s):
        row = rows[s.center]
        if s.start <= s.end:
            return row[s.end+1] - row[s.start]
        return row[-1] - row[s.start] + row[s.end+1]

    def matches(self, blob):
        stars, cross = blob.fingerprint()
        total = sum(self.row_count(self.all_prefix, s) for s in stars)
        hits = sum(self.row_count(self.prefix, s) for s in stars)
        collisions = set()
        for a, b in combinations(stars,2):
            if a.center != b.center:
                key = pair(a.center,b.center)
            else:
                # This is a shared chord endpoint. The two arcs also meet at the other endpoint.
                key = blob.chord
            if nontrivial(*key,self.n) and a.contains(key) and b.contains(key):
                collisions.add(key)
        for key in collisions:
            redundant = sum(s.contains(key) for s in stars) - 1
            total -= redundant
            hits -= redundant * (key in self.present)
        for key in set(cross):
            if not any(s.contains(key) for s in stars):
                total += 1
                hits += key in self.present
        return total == hits == len(self.present)


def candidates(order, level=None):
    n = len(order)
    if level in (None, 1):
        for h in range(n):
            yield Blob(order,(h,))
    if level in (None, 2):
        for u, v in combinations(range(n),2):
            for h in range(u,v):
                for k in chain(range(v,n),range(u)):
                    yield Blob(order,(h,k),(u,v))


def distance_tables(blob):
    """Independent switching verifier using graph distances in each displayed tree."""
    n = len(blob.order)
    outer = []
    chord_endpoints = {}
    for i in range(n):
        if i in blob.chord:
            chord_endpoints[i] = n + len(chord_endpoints)
            outer.append(chord_endpoints[i])
        outer.append(i)
    leaf_base = len(outer)
    leaf = {name: leaf_base+i for i,name in enumerate(blob.order)}
    edges = {pair(outer[i-1],a) for i,a in enumerate(outer)}
    edges.update(pair(i,leaf[x]) for i,x in enumerate(blob.order))
    if blob.chord:
        a,b = blob.chord
        edges.add(pair(chord_endpoints[a],chord_endpoints[b]))
    removed = []
    for h in blob.hybrids:
        i = outer.index(h)
        removed.append((pair(h,outer[i-1]),pair(h,outer[(i+1)%len(outer)])))
    for cut in product(*removed):
        graph = {v: [] for v in range(leaf_base+n)}
        for x,y in edges.difference(cut):
            graph[x].append(y)
            graph[y].append(x)
        assert sum(len(row) for row in graph.values()) == 2*(len(graph)-1)
        table = {}
        for x, source in leaf.items():
            visited = {source: 0}
            queue = deque([source])
            while queue:
                u = queue.popleft()
                for v in graph[u]:
                    if v not in visited:
                        visited[v] = visited[u]+1
                        queue.append(v)
            assert len(visited) == len(graph)
            for y, target in leaf.items():
                table[x,y] = visited[target]
        yield table


def displayed_quartets(blob):
    distances = list(distance_tables(blob))
    for q in combinations(sorted(blob.order),4):
        mask = 0
        for d in distances:
            scores = [d[q[a],q[b]] + d[q[c],q[e]] for (a,b),(c,e) in PAIRINGS]
            mask |= 1 << scores.index(min(scores))
        yield q, mask


def recover(taxa, table, level=None):
    taxa = tuple(sorted(taxa))
    if len(taxa) < 4 or len(set(taxa)) != len(taxa):
        raise ValueError("need at least four distinct taxa")
    allowed = set(taxa)
    if len(table) != comb(len(taxa),4) or any(
        len(q) != 4 or q != tuple(sorted(set(q))) or any(x not in allowed for x in q)
        or mask not in range(1,7) for q, mask in table.items()
    ):
        raise ValueError("need complete quartet support with one or two resolved splits per quartet")
    order = circular_order(taxa,table)
    target = Fingerprint(len(order),present_splits(order,table))
    for blob in candidates(order,level):
        if not target.matches(blob):
            continue
        if any(table[q] != mask for q,mask in displayed_quartets(blob)):
            raise ValueError("quartet table disagrees with its circular split fingerprint")
        return blob
    raise ValueError("no consistent bloblet in the requested class")
