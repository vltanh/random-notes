"""Independent subset, interval history, and output-sensitive replay."""

from fractions import Fraction
from graphlib import CycleError, TopologicalSorter
from itertools import combinations, product
from random import Random
from time import perf_counter

from affine import affine_instance
from solve import Instance, Optimum, ScenarioTable


def feasible(instance, chosen):
    selected = set(chosen)
    for is_exact, terms in instance.obligations:
        size = len(selected & terms)
        if size == 0 or (is_exact and size != 1):
            return False
    for a, b, first, second in instance.rules:
        if (a in selected, b in selected) == (first, second):
            return False
    graph = {i: [] for i in chosen}
    for a, b in instance.precedence:
        if a in selected and b in selected:
            graph[b].append(a)
    try:
        tuple(TopologicalSorter(graph).static_order())
    except CycleError:
        return False
    return True


def verify_exhaustive(instance):
    solutions = []
    lowest = None
    n = len(instance.names)
    for choices in product((0, 1), repeat=n):
        chosen = tuple(i for i, yes in enumerate(choices) if yes)
        if not feasible(instance, chosen):
            continue
        cost = sum(instance.costs[i] for i in chosen)
        if lowest is None or cost < lowest:
            lowest = cost
            solutions = [chosen]
        elif cost == lowest:
            solutions.append(chosen)
    result = ScenarioTable(instance)
    if lowest is None:
        assert result.optimum is None
    else:
        assert result.optimum == Optimum(lowest, len(solutions))
        assert list(result.solutions(range(len(solutions)))) == solutions
        for solution in solutions:
            rank = {event: i for i, event in enumerate(result.order(solution))}
            for tail, head in instance.precedence:
                if tail in rank and head in rank:
                    assert rank[tail] < rank[head]
    return len(solutions)


def conditional_rules_fixtures():
    rng = Random(200903)
    checked = 0
    solutions = 0
    for n in range(1, 10):
        pairs = list(combinations(range(n), 2))
        for _ in range(45):
            costs = tuple(Fraction(rng.randrange(5), rng.randrange(1, 5)) for _ in range(n))
            obligations = tuple((bool(rng.randrange(2)),
                                 frozenset(rng.sample(range(n), rng.randrange(1, n + 1))))
                                for _ in range(rng.randrange(5)))
            rules = tuple((a, b, rng.randrange(2), rng.randrange(2))
                          for a, b in rng.sample(pairs, rng.randrange(len(pairs) + 1)))
            arcs = tuple((a, b) if rng.randrange(2) else (b, a)
                         for a, b in rng.sample(pairs, rng.randrange(len(pairs) + 1)))
            instance = Instance(tuple(map(str, range(n))), costs, obligations, rules, arcs)
            solutions += verify_exhaustive(instance)
            checked += 1
    return checked, solutions


def linearized_history(edges, rows, length, opening, extension):
    cost = Fraction(0)
    for p, c in edges:
        previous = 0
        for i in range(length):
            direction = rows[c][i] - rows[p][i]
            if direction:
                cost += extension if direction == previous else opening
            previous = direction
    return cost


def affine_fixtures():
    rng = Random(8122)
    trees = ([(0, 1), (0, 2)], [(0, 1), (0, 2), (1, 3), (1, 4)])
    tested = 0
    for edges in trees:
        vertices = sorted(set(v for edge in edges for v in edge))
        leaves = sorted(set(vertices) - {parent for parent, _ in edges})
        internals = sorted(set(vertices) - set(leaves))
        for length in (1, 2, 3, 4):
            for _ in range(7):
                rows = {i: tuple(rng.randrange(2) for _ in range(length)) for i in leaves}
                opening = Fraction(rng.randrange(4), rng.randrange(1, 4))
                extension = Fraction(rng.randrange(4), rng.randrange(1, 4))
                instance, occupancies, templates = affine_instance(
                    edges, rows, vertices, length, opening, extension)
                best_cost = None
                best_rows = set()
                for vectors in product(product((0, 1), repeat=length), repeat=len(internals)):
                    complete = {**rows, **dict(zip(internals, vectors))}
                    cost = linearized_history(edges, complete, length, opening, extension)
                    if best_cost is None or cost < best_cost:
                        best_cost = cost
                        best_rows.clear()
                    if cost == best_cost:
                        best_rows.add(vectors)
                result = ScenarioTable(instance)
                assert result.optimum == Optimum(best_cost, len(best_rows))
                returned = set()
                for optimum in result.solutions(range(result.optimum.count)):
                    chosen_names = set(instance.names[i] for i in optimum)
                    vectors = tuple(tuple(int(occupancies[v, c, 1] in chosen_names)
                                          for c in range(length)) for v in internals)
                    complete = {**rows, **dict(zip(internals, vectors))}
                    assert linearized_history(edges, complete, length, opening, extension) == best_cost
                    for parent, child, left, right, a, b in (
                            templates[name] for name in chosen_names & templates.keys()):
                        assert all((complete[parent][i], complete[child][i]) == (a, b)
                                   for i in range(left, right))
                    returned.add(vectors)
                assert returned == best_rows
                tested += 1
    return tested


def main():
    assert verify_exhaustive(Instance(
        ("a", "b", "c", "d"), (0,) * 4,
        tuple((True, frozenset({i})) for i in range(4)), (),
        ((0, 1), (1, 2), (2, 3), (3, 0)))) == 0
    assert verify_exhaustive(Instance(("a",), (1,), (), (), ((0, 0),))) == 1
    assert verify_exhaustive(Instance(("a",), (1,), ((True, frozenset()),), (), ())) == 0
    checked, optima = conditional_rules_fixtures()
    tested = affine_fixtures()
    size = 2000
    independent = Instance(tuple(map(str, range(2 * size))), (1,) * (2 * size),
                           tuple((True, frozenset({2 * i, 2 * i + 1})) for i in range(size)),
                           (), ())
    start = perf_counter()
    table = ScenarioTable(independent)
    assert table.optimum == Optimum(size, 2**size)
    assert table.at_rank(0) == tuple(range(1, 2 * size, 2))
    assert table.at_rank(2**size - 1) == tuple(range(0, 2 * size, 2))
    assert max(len(layer) for layer in table.layers) == 2
    print(f"Independent subset-and-order fixtures: {checked}, optimal event sets: {optima}")
    print(f"Exact fixed-alignment affine reconstruction contrasts: {tested}")
    print(f"Compressed 2^{size} tied scenarios to {sum(map(len, table.layers))} states")
    print(f"2^{size} benchmark plus endpoint unranking: {perf_counter() - start:.3f} seconds")


if __name__ == "__main__":
    main()
