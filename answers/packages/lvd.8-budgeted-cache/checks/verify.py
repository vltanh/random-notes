"""Check exact cache optimality, rolling replay, and likelihood equality."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from budget import (Interval, optimize, peak_size, projection_trace, replay,
                    reuse_intervals, select_intervals)
from two_clades import abstract_patterns, clade_value, compare_grid, likelihood


def exhaustive_profit(intervals, times, capacity):
    """Brute-force retention subsets independent of the flow algorithm."""
    result = 0
    for n in range(1, len(intervals) + 1):
        for subset in combinations(intervals, n):
            occupancy = [sum(span.start <= t < span.stop for span in subset)
                         for t in range(times)]
            if max(occupancy, default=0) <= capacity:
                result = max(result, sum(span.saving for span in subset))
    return result


def tested_traces():
    rng = random.Random(665)
    profiles = intervals_checked = 0
    for _ in range(200):
        active = {}
        trace = []
        for _ in range(rng.randint(3, 14)):
            component = rng.randrange(3)
            key = rng.choice([x for x in range(4) if x != active.get(component)])
            trace.append((component, key))
            active[component] = key
        costs = {component: rng.randrange(8) for component in range(3)}
        candidates = reuse_intervals(trace, costs)
        intervals_checked += len(candidates)
        for capacity in range(4):
            chosen = optimize(trace, costs, capacity)
            assert peak_size(chosen, len(trace)) <= capacity
            savings = sum(span.saving for span in chosen)
            assert savings == exhaustive_profit(candidates, len(trace), capacity)

            spend = 0

            def compute(component, key):
                nonlocal spend
                spend += costs[component]
                return component, key

            expected = {}
            for update, running in zip(trace, replay([(e,) for e in trace], chosen, compute, dict),
                                       strict=True):
                expected[update[0]] = update
                assert running == expected
            assert spend == sum(costs[component] for component, _ in trace) - savings
            profiles += 1

    trace = [(0, "a0"), (1, "b0"), (1, "b1"), (1, "b0"), (0, "a1"), (0, "a0")]
    chosen = optimize(trace, {0: 5, 1: 7}, 1)
    assert [(span.start, span.stop) for span in chosen] == [(2, 3), (4, 5)]
    assert sum(span.saving for span in chosen) == 12
    return profiles, intervals_checked


def stress_flow():
    rng = random.Random(816)
    count = 0
    for _ in range(120):
        candidates = []
        for key in range(rng.randint(5, 10)):
            a, b = sorted(rng.sample(range(12), 2))
            candidates.append(Interval(a, b, (0, key), rng.randint(1, 20)))
        for capacity in (1, 2, 3):
            selected = select_intervals(candidates, 12, capacity)
            assert peak_size(selected, 12) <= capacity
            assert sum(span.saving for span in selected) == exhaustive_profit(candidates, 12, capacity)
            count += 1
    return count


def exact_site_cases():
    rng = random.Random(4627)
    columns_checked = 0
    for _ in range(30):
        columns = [tuple(rng.choice([0, 1, None]) for _ in range(6)) for _ in range(20)]
        projections = ((0, 1, 2), (3, 4, 5))
        sites = list(projection_trace(columns, projections))
        requests = [event for site in sites for event in site]
        expected = [likelihood(clade_value(column[:3]), clade_value(column[3:])) for column in columns]
        for capacity in (0, 2, 8):
            chosen = optimize(requests, {0: 5, 1: 5}, capacity)
            obtained = list(replay(sites, chosen, lambda _, p: clade_value(p),
                                   lambda tables: likelihood(tables[0], tables[1])))
            assert obtained == expected
            columns_checked += len(columns)
    return columns_checked


def coded_examples():
    records = []
    for width in (4, 8, 16):
        keys = abstract_patterns(width)
        distances = [sum(a != b for a, b in zip(x, y, strict=True))
                     for x, y in combinations(keys, 2)]
        assert min(distances) == width // 2 == max(distances)
        columns, cached, misses, requests, selected = compare_grid(width, 2 * (width - 1))
        direct = [likelihood(clade_value(p[:width]), clade_value(p[width:])) for p in columns]
        assert cached == direct and misses == 2 * width
        assert peak_size(selected, len(requests)) == width - 1
        changed = sum(sum(a != b for a, b in zip(x, y, strict=True))
                      for x, y in zip(columns, columns[1:]))
        lower_all_orders = (len(columns) - 1) * width // 2
        assert changed >= lower_all_orders
        records.append({
            "taxa": 2 * width, "unique_columns": len(columns),
            "frontier_requests": len(requests), "frontier_misses": misses,
            "selected_intervals": len(selected), "archive_peak": peak_size(selected, len(requests)),
            "any_order_leaf_update_lower_bound": lower_all_orders,
            "cached_table_evaluations": misses * (2 * width - 1) + len(columns),
        })
    return records


def grid_once_capacity():
    gen = random.Random(151)
    total = 0
    for width in (2, 3, 4, 6):
        columns = list(product(range(width), repeat=2))
        cases = permutations(columns) if width == 2 else (
            gen.sample(columns, len(columns)) for _ in range(40))
        for order in cases:
            sites = projection_trace(order, ((0,), (1,)))
            trace = [event for requests in sites for event in requests]
            assert peak_size(reuse_intervals(trace, {0: 1, 1: 1}), len(trace)) >= width - 1
            total += 1
    return total


if __name__ == "__main__":
    profiles, intervals = tested_traces()
    print(json.dumps({
        "brute_force_capacity_comparisons": profiles,
        "candidate_intervals": intervals,
        "direct_interval_stress_comparisons": stress_flow(),
        "exact_rational_likelihoods": exact_site_cases(),
        "orthogonal_code_examples": coded_examples(),
        "grid_order_capacity_checks": grid_once_capacity(),
        "rolling_archive_overlap_example_saving": 12,
    }, indent=2, sort_keys=True))
