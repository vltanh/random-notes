"""Cross-check local bounds, exact cached messages and native branch optima."""

from math import inf, isclose
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from instances import alternating_spine, normal_spines, stacked_galls
from lineage_bounds import CachedJunction, Problem, factor_bound
from native_models import pps


def check_solution(problem, junction, expected, pins):
    assert junction.value == expected
    lineage = junction.labeling()
    if expected == inf:
        assert lineage is None
        return
    assert all(lineage[v] in allowed for v, allowed in enumerate(problem.domain))
    assert all(bool(lineage[v] & problem.bits[s]) == wanted for v, s, wanted in pins)
    assert sum(term.local(tuple(lineage[v] for v in term.scope))
               for term in problem.factor) == expected


def exact(graph, alphabet, repetitions):
    problem = Problem(graph, alphabet)
    base = factor_bound(problem)
    junction = CachedJunction(problem)
    native = pps(graph, alphabet)
    opt = native.solve(True)
    lp = native.solve(False)
    assert lp <= base+1e-8 <= opt+2e-8
    assert opt == junction.value
    assert isclose(junction.lp_value(), opt, abs_tol=1e-8)
    check_solution(problem, junction, opt, [])
    branch = Random(104 + len(graph.labels))
    vertices = [v for v, label in enumerate(graph.labels) if label is None]
    pins = {}
    entries = len(junction.decomposition.order)
    touched = 0
    compare_count = 0
    for _ in range(repetitions):
        v = branch.choice(vertices)
        s = branch.choice(alphabet)
        required = branch.choice([False, True, None])
        if required is None:
            pins.pop((v, s), None)
        else:
            pins[v, s] = required
        score = junction.pin(v, s, required)
        fresh = pps(graph, alphabet)
        fresh.equalities.extend(({("a", u, a): 1}, int(include))
                                for (u, a), include in pins.items())
        reference = fresh.solve(True)
        assert score == reference
        entries_after = 1
        at = v
        while (at := junction.decomposition.parent[at]) is not None:
            entries_after += 1
        assert junction.last_touched == entries_after <= entries
        touched += entries_after
        current = [(u, a, include) for (u, a), include in pins.items()]
        check_solution(problem, junction, reference, current)
        if compare_count < 2 or required is None:
            stronger = factor_bound(problem, current)
            bag_lp = junction.lp_value()
            assert bag_lp == reference or isclose(bag_lp, reference, abs_tol=1e-8)
            native_after = pps(graph, alphabet)
            native_after.equalities.extend(({("a", u, a): 1}, int(include))
                                          for (u, a), include in pins.items())
            assert native_after.solve(False) <= stronger+1e-8 <= reference+2e-8
            compare_count += 1
    return touched, compare_count, entries * repetitions, lp, base, opt


def main():
    studies = []
    for length in range(2, 11):
        studies.append(exact(alternating_spine(length).graph, (0, 1), 8))
        _, _, _, lp, lifted, opt = studies[-1]
        assert isclose(lp, 0.5, abs_tol=1e-8)
        assert isclose(lifted, (length+1)//2, abs_tol=1e-8)
        assert isclose(opt, lifted, abs_tol=1e-8)
    for depth in range(2, 10):
        for diamond in (False, True):
            studies.append(exact(stacked_galls(depth, diamond=diamond).graph, (0, 1), 8))
            _, _, _, lp, lifted, opt = studies[-1]
            assert isclose(lp, (2 if diamond else 1)/2**depth, abs_tol=1e-8)
            assert opt == 1
            if not diamond:
                assert isclose(lifted, 1, abs_tol=1e-8)
    for length in range(2, 8):
        graph = stacked_galls(length, diamond=True).graph
        terminal = len(graph.labels)-1
        graph.labels[next(v for v, state in enumerate(graph.labels)
                          if state == 0 and v != terminal)] = 2
        studies.append(exact(graph, (0, 1, 2), 8))
    for segments in range(1, 5):
        graph = normal_spines(segments).graph
        native = pps(graph).solve(False)
        strengthened = factor_bound(Problem(graph, (0, 1)))
        assert isclose(native, 1.5, abs_tol=1e-8)
        assert isclose(strengthened, native, abs_tol=1e-8)

    branch_count = 8 * len(studies)
    print(f"Checked {len(studies)} exact width-two instances, {branch_count} incremental "
          f"branch states and {sum(row[1] for row in studies)} pinned LP comparisons.")
    print(f"Refreshed {sum(row[0] for row in studies)} of {sum(row[2] for row in studies)} "
          "bag messages from full rebuilds. Verified four local-gap stress tests.")


if __name__ == "__main__":
    main()
