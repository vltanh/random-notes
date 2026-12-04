"""Compare rolling arithmetic with reusable frontier plans on abstract patterns."""
import argparse
from itertools import product
import json
from pathlib import Path
import platform
import sys
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from budget import optimize, peak_size, projection_trace, replay
from two_clades import abstract_patterns, clade_value, likelihood, merge


class RollingClade:
    """Maintain the current complete-binary clade's conditional vectors."""
    def __init__(self, width):
        self.previous = None
        self.levels = [[] for _ in range(width.bit_length())]
        for height, row in enumerate(self.levels):
            row.extend([None] * (width >> height))
        self.work = 0

    def advance(self, observation):
        if self.previous is None:
            changed = set(range(len(observation)))
        else:
            changed = {i for i, (left, right) in enumerate(
                zip(self.previous, observation, strict=True)) if left != right}
        self.previous = observation
        for i in changed:
            state = observation[i]
            self.levels[0][i] = 1 - state, state
        self.work += len(changed)
        for height in range(1, len(self.levels)):
            changed = {i // 2 for i in changed}
            above, below = self.levels[height], self.levels[height - 1]
            for i in changed:
                above[i] = merge(below[2 * i], below[2 * i + 1])
            self.work += len(changed)
        return self.levels[-1][0]


def benchmark(width, repetitions):
    keys = abstract_patterns(width)
    patterns = [left + right for left, right in product(keys, repeat=2)]
    capacity = 2 * (width - 1)
    start = perf_counter()
    requests = list(projection_trace(patterns, (range(width), range(width, 2 * width))))
    trace = [entry for row in requests for entry in row]
    chosen = optimize(trace, {0: 2 * width - 1, 1: 2 * width - 1}, capacity)
    plan_time = perf_counter() - start

    rolling_times = []
    archived_times = []
    for _ in range(repetitions):
        start = perf_counter()
        a, b = RollingClade(width), RollingClade(width)
        rolling = [likelihood(a.advance(p[:width]), b.advance(p[width:])) for p in patterns]
        rolling_times.append(perf_counter() - start)
        rolling_work = a.work + b.work + len(patterns)

        start = perf_counter()
        archived_work = len(patterns)

        def compute(_, key):
            nonlocal archived_work
            archived_work += 2 * width - 1
            return clade_value(key)

        archived = list(replay(requests, chosen, compute,
                               lambda table: likelihood(table[0], table[1])))
        archived_times.append(perf_counter() - start)
        assert archived == rolling

    return {
        "taxa": 2 * width,
        "unique_columns": len(patterns),
        "archive_slots_peak": peak_size(chosen, len(trace)),
        "rolling_table_evaluations": rolling_work,
        "cached_table_evaluations": archived_work,
        "repetitions": repetitions,
        "python": platform.python_version(),
        "seconds_plan": round(plan_time, 6),
        "seconds_rolling_best": round(min(rolling_times), 6),
        "seconds_archive_replay_best": round(min(archived_times), 6),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=32)
    parser.add_argument("--repetitions", type=int, default=3)
    args = parser.parse_args()
    if args.repetitions < 1:
        parser.error("at least one repetition is required")
    print(json.dumps(benchmark(args.width, args.repetitions), indent=2, sort_keys=True))
