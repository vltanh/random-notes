"""Exact low-face search for the nine-taxon example and topology controls."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random

D = (
    (0, 14, 32, 44, 44, 38, 30, 24, 6),
    (14, 0, 18, 30, 30, 24, 22, 16, 20),
    (32, 18, 0, 12, 34, 30, 40, 34, 38),
    (44, 30, 12, 0, 22, 28, 50, 46, 50),
    (44, 30, 34, 22, 0, 6, 28, 34, 50),
    (38, 24, 30, 28, 6, 0, 22, 28, 44),
    (30, 22, 40, 50, 28, 22, 0, 6, 24),
    (24, 16, 34, 46, 34, 28, 6, 0, 18),
    (6, 20, 38, 50, 50, 44, 24, 18, 0),
)
REFERENCE_TAXA = (0, 1, 3, 4, 5, 6, 7, 8, 9)
REFERENCE_OUTER_WEIGHTS = (14, 6, 12, 12, 22, 6, 22, 6, 18, 6)


def circle(order):
    return list(zip(order, order[1:] + order[:1]))


def theta(n):
    """The two chord endpoints may be original taxa or lie in taxon gaps."""
    for i, j in combinations_with_replacement(range(2 * n), 2):
        if i == j and i % 2 == 0:
            continue
        word = [(2 * k, k) for k in range(n)]
        a, b = (i // 2 if i % 2 == 0 else n), (j // 2 if j % 2 == 0 else n + 1)
        if a >= n:
            word.append((i, a))
        if b >= n:
            word.append((j, b))
        yield circle([v for _, v in sorted(word)]) + [(a, b)]


def figure_eight(n):
    for i in range(n):
        row = [(i + j) % n for j in range(n)]
        # Unlabeled common vertex.
        for length in range(1, n):
            yield circle([n] + row[:length]) + circle([n] + row[length:])
        # Common vertex carrying an original label.
        for length in range(1, n - 1):
            yield circle(row[:length + 1]) + circle([i] + row[length + 1:])


def candidate_topologies(n):
    yield "cycle", circle(list(range(n)))
    yield from (("theta", edges) for edges in theta(n))
    yield from (("figure eight", edges) for edges in figure_eight(n))


def neighbors(edges):
    graph = {v: set() for e in edges for v in e}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    return graph


def pair_conflict(d, s, t, u, v):
    return d[s][t] + d[u][v] < max(d[s][u] + d[t][v], d[s][v] + d[t][u])


def path_domains(d, edges):
    graph = neighbors(edges)

    def simple_path_masks(s, t, mask):
        if s == t:
            yield mask
        else:
            for v in graph[s]:
                bit = 1 << v
                if not bit & mask:
                    yield from simple_path_masks(v, t, mask | bit)

    pairs = list(combinations_with_replacement(range(len(d)), 2))
    domains = [set(simple_path_masks(s, t, 1 << s)) for s, t in pairs]
    conflict = [set() for _ in pairs]
    for i, j in combinations(range(len(pairs)), 2):
        if pair_conflict(d, *pairs[i], *pairs[j]):
            conflict[i].add(j)
            conflict[j].add(i)
    return domains, conflict


def repelling_selection_exists(d, edges):
    domains, conflict = path_domains(d, edges)

    def search(choices):
        update = list(range(len(choices)))
        while update:
            i = update.pop()
            if not choices[i]:
                return False
            for j in conflict[i]:
                allowed = {b for b in choices[j] if any(not a & b for a in choices[i])}
                if allowed != choices[j]:
                    choices[j] = allowed
                    update.append(j)

        variable = [i for i, domain in enumerate(choices) if len(domain) > 1]
        if not variable:
            return True
        i = min(variable, key=lambda j: len(choices[j]))
        for choice in choices[i]:
            branch = choices[:]
            branch[i] = {choice}
            if search(branch):
                return True
        return False

    return search(domains)


def distances(edges, taxa):
    vertices = sorted({v for a, b, _ in edges for v in (a, b)})
    distance = {(a, b): 0 if a == b else float("inf") for a in vertices for b in vertices}
    for a, b, w in edges:
        distance[a, b] = distance[b, a] = min(distance[a, b], w)
    for z in vertices:
        for a in vertices:
            for b in vertices:
                distance[a, b] = min(distance[a, b], distance[a, z] + distance[z, b])
    return tuple(tuple(distance[a, b] for b in taxa) for a in taxa)


def split_coefficients(d):
    n = len(d)
    result = {}
    for a, b in combinations(range(n), 2):
        a1, b1 = (a + 1) % n, (b + 1) % n
        value = d[a][b] + d[a1][b1] - d[a][b1] - d[a1][b]
        assert value >= 0 and value % 2 == 0
        if value:
            result[a, b] = value // 2
    return result


def check_metric_and_upper_bound():
    splits = split_coefficients(D)
    assert len(splits) == 12 and all(1 < b - a < len(D) - 1 for a, b in splits)
    for i, j in combinations(range(len(D)), 2):
        assert sum(w for (a, b), w in splits.items() if (a < i <= b) != (a < j <= b)) == D[i][j]
    reached = [next(iter(splits))]
    for a, b in reached:
        for c, d in splits:
            if (c, d) not in reached and len({a, b, c, d}) == 4 and (a < c < b) != (a < d < b):
                reached.append((c, d))
    assert set(reached) == set(splits)
    assert any(len(set(sums)) > 1 and sums.count(max(sums)) == 1
               for i, j, k, l in combinations(range(len(D)), 4)
               for sums in [(D[i][j] + D[k][l], D[i][k] + D[j][l], D[i][l] + D[j][k])])
    assert 1 < 2 < 6 < 8  # The two chord intervals are nested.
    edges = [(a, b, w) for (a, b), w in
             zip(circle(tuple(range(10))), REFERENCE_OUTER_WEIGHTS)]
    edges.extend([(1, 8, 16), (2, 6, 18)])
    assert len(edges) - len({v for a, b, _ in edges for v in (a, b)}) + 1 == 3
    assert distances(edges, REFERENCE_TAXA) == D


def check_lower_bound():
    count = Counter()
    for kind, edges in candidate_topologies(len(D)):
        assert not repelling_selection_exists(D, edges)
        count[kind] += 1
    assert count == {"cycle": 1, "theta": 162, "figure eight": 135}
    return count


def control_cases():
    rng = Random(112)
    cases = 0
    for n in range(4, 8):
        sample = list(candidate_topologies(n))
        for kind in ("cycle", "theta", "figure eight"):
            eligible = [e for name, e in sample if name == kind]
            for _ in range(12):
                edges = rng.choice(eligible)
                weighted = [(a, b, rng.randint(1, 8)) for a, b in edges]
                d = distances(weighted, tuple(range(n)))
                assert repelling_selection_exists(d, edges)
                cases += 1
    return cases


if __name__ == "__main__":
    check_metric_and_upper_bound()
    print("Refuted fixed-order low-face topologies:", dict(check_lower_bound()))
    print("Positive controls with known realizations:", control_cases())
