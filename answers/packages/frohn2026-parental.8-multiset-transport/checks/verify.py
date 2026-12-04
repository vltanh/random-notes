"""Compare transport solutions with explicit unfolded-prefix Sankoff optimization."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from fixtures import star_metric_diamond, weighted_diamond
from weighted_pps import Network, Problem, solve


def paths(net):
    _, outgoing = net.incidence()
    occurrences = {v: [] for v in net.vertices}
    occurrences[net.root].append(())
    for u in net.topological_order():
        for e in outgoing[u]:
            v = net.arcs[e][1]
            occurrences[v].extend(prefix+(e,) for prefix in occurrences[u])
    return occurrences


def exact_in_unfolding(problem):
    occurrences = paths(problem.network)
    target_sets = [(v, s, 1) for v, s in problem.leaf_labels.items()]
    target_sets.extend((v, s, count) for (v, s), count in problem.required.items())
    possible = [tuple(combinations(occurrences[v], count)) for v, _, count in target_sets]
    best = float("inf")
    for selection in product(*possible):
        pinned, retains = {}, {()}
        valid = True
        for (_, state, _), copies in zip(target_sets, selection, strict=True):
            for path in copies:
                if path in pinned:
                    valid = False
                    break
                pinned[path] = state
                retains.update(path[:i] for i in range(1, len(path)+1))
        if not valid:
            continue
        children = {path: [] for path in retains}
        for p in retains-{()}:
            children[p[:-1]].append(p)
        table = {}
        for path in sorted(retains, key=len, reverse=True):
            for state in problem.alphabet:
                if path in pinned and state != pinned[path]:
                    table[path, state] = float("inf")
                    continue
                table[path, state] = sum(min(problem.cost(c[-1], state, t)+table[c, t]
                                             for t in problem.alphabet)
                                         for c in children[path])
        best = min(best, min(table[(), s] for s in problem.alphabet))
    return None if best == float("inf") else best


def verify_solution(problem, result, expected):
    if expected is None:
        assert result is None
        return
    assert result.cost == expected
    net = problem.network
    counts = {}
    for path, state in result.occurrences.items():
        vertex = net.root
        for i, e in enumerate(path):
            assert path[:i] in result.occurrences
            assert net.arcs[e][0] == vertex
            vertex = net.arcs[e][1]
        counts[vertex, state] = counts.get((vertex, state), 0)+1
    for v, s in problem.leaf_labels.items():
        assert counts.get((v, s)) == 1
        assert all(counts.get((v, other), 0) == 0 for other in problem.alphabet if other != s)
    assert all(counts.get(key, 0) >= count for key, count in problem.required.items())
    assert sum(problem.cost(p[-1], result.occurrences[p[:-1]], s)
               for p,s in result.occurrences.items() if p) == expected


def general_dag(override, demand=1):
    # A three-way merge, arbitrary costs, and required colors at internal vertices.
    arcs = ((0,1),(0,2),(0,3),(1,4),(2,4),(3,4),(1,5),(2,6),(3,7),(4,8),(8,9),(8,10))
    net = Network(tuple(range(11)), arcs, 0)
    require = {(4, 0): demand, (4, 2): 1, (2, 1): 1}

    def cost(e, a, b):
        return 0 if a == b else F((e+override) % 3+1, 2)*(1+int(a > b))

    return Problem(net, (0, 1, 2), {5: 0, 6: 1, 7: 2, 9: 1, 10: 2}, require, cost)


def main():
    cases = 0
    for high in (2, 3, 10, 25, 100):
        problem = weighted_diamond(high)
        expected = exact_in_unfolding(problem)
        assert expected == 1
        verify_solution(problem, solve(problem), expected)
        assert solve(problem, distinct=True).cost == high
        cases += 1
    problem = star_metric_diamond()
    expected = exact_in_unfolding(problem)
    assert expected == 4
    verify_solution(problem, solve(problem), expected)
    assert solve(problem, distinct=True).cost == 5
    cases += 1
    for offset in range(3):
        for demand in (1, 2, 3):
            problem = general_dag(offset, demand)
            target = exact_in_unfolding(problem)
            verify_solution(problem, solve(problem), target)
            cases += 1
    hamming_cases = 0
    for offset in range(3):
        general = general_dag(offset)
        problem = Problem(general.network, general.alphabet, general.leaf_labels,
                          general.required, lambda _, a, b: int(a != b))
        target = exact_in_unfolding(problem)
        verify_solution(problem, solve(problem), target)
        verify_solution(problem, solve(problem, distinct=True), target)
        hamming_cases += 1
    print(f"Verified {cases + hamming_cases} weighted or pinned DAGs against explicit "
          "unfolded-tree enumeration. Checked six restricted distinct-state optima "
          "and three Hamming instances with internal state-membership pins.")


if __name__ == "__main__":
    main()
