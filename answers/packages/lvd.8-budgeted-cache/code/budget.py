"""Exact offline archive schedule for equal-sized LvD frontier tables."""
from dataclasses import dataclass
from heapq import heappop, heappush


@dataclass(frozen=True)
class Interval:
    start: int
    stop: int
    item: tuple
    saving: int


@dataclass
class Arc:
    to: int
    back: int
    capacity: int
    cost: int


def projection_trace(columns, projections):
    """Yield one tuple of (component, projection) requests per site."""
    missing = object()
    previous = [missing] * len(projections)
    for column in columns:
        requests = []
        for component, positions in enumerate(projections):
            key = tuple(column[i] for i in positions)
            if key != previous[component]:
                previous[component] = key
                requests.append((component, key))
        yield tuple(requests)


def reuse_intervals(requests, costs):
    active = {}
    displaced = {}
    intervals = []
    for time, (component, key) in enumerate(requests):
        old = active.get(component)
        item = component, key
        if old == item:
            raise ValueError("the request trace should omit unchanged active keys")
        if old is not None:
            displaced[old] = time
        start = displaced.pop(item, None)
        if start is not None:
            intervals.append(Interval(start, time, item, costs[component]))
        active[component] = item
    return intervals


def peak_size(intervals, times):
    delta = [0] * (times + 1)
    for slot in intervals:
        delta[slot.start] += 1
        delta[slot.stop] -= 1
    active = peak = 0
    for change in delta:
        active += change
        peak = max(peak, active)
    return peak


def select_intervals(intervals, times, capacity):
    """Choose maximum saving subject to capacity at every archive slot."""
    if capacity < 0:
        raise ValueError("archive capacity must be nonnegative")
    if capacity == 0:
        return []
    if capacity >= peak_size(intervals, times):
        return list(intervals)

    graph = [[] for _ in range(times + 1)]

    def add_arc(a, b, available, price):
        forward = Arc(b, len(graph[b]), available, price)
        reverse = Arc(a, len(graph[a]), 0, -price)
        graph[a].append(forward)
        graph[b].append(reverse)
        return forward

    for time in range(times):
        add_arc(time, time + 1, capacity, 0)
    selection = [add_arc(slot.start, slot.stop, 1, -slot.saving)
                 for slot in intervals]

    # Initially all nonzero-capacity arcs go forward, so one DAG pass
    # gives shortest-path potentials for reduced-cost Dijkstra.
    potential = [0] * (times + 1)
    for current, outgoing in enumerate(graph):
        for arc in outgoing:
            if arc.capacity:
                potential[arc.to] = min(potential[arc.to], potential[current] + arc.cost)

    sent = 0
    while sent < capacity:
        distances = [None] * (times + 1)
        predecessor = [None] * (times + 1)
        distances[0] = 0
        queue = [(0, 0)]
        while queue:
            distance, current = heappop(queue)
            if distance != distances[current]:
                continue
            for arc in graph[current]:
                if not arc.capacity:
                    continue
                revised = distance + arc.cost + potential[current] - potential[arc.to]
                if distances[arc.to] is None or revised < distances[arc.to]:
                    distances[arc.to] = revised
                    predecessor[arc.to] = current, arc
                    heappush(queue, (revised, arc.to))

        path = []
        current = times
        amount = capacity - sent
        while current:
            parent, arc = predecessor[current]
            path.append((parent, arc))
            amount = min(amount, arc.capacity)
            current = parent
        for parent, arc in path:
            arc.capacity -= amount
            graph[arc.to][arc.back].capacity += amount
        for index, distance in enumerate(distances):
            # Each time arc still had residual capacity before this
            # augmentation, because sent was smaller than capacity.
            potential[index] += distance
        sent += amount

    return [slot for slot, arc in zip(intervals, selection, strict=True) if not arc.capacity]


def optimize(requests, costs, capacity):
    """Choose the least total miss cost for the specified rolling request trace."""
    if any(not isinstance(c, int) or c < 0 for c in costs.values()):
        raise ValueError("costs must be nonnegative integers")
    intervals = reuse_intervals(requests, costs)
    return select_intervals(intervals, len(requests), capacity)


def replay(site_requests, selected, compute, combine):
    """Yield a score per site from exact component table operations.

    compute(component, key) returns a current numerical table.
    combine(active_tables) assembles the corresponding site likelihood.
    """
    starts = {span.start: span for span in selected}
    stops = {span.stop: span for span in selected}
    active = {}
    archived = {}
    time = 0
    for row in site_requests:
        for component, key in row:
            hit = stops.get(time)
            value = archived.pop(hit.item) if hit is not None else compute(component, key)
            keep = starts.get(time)
            if keep is not None:
                archived[keep.item] = active[component]
            active[component] = value
            time += 1
        yield combine(active)
