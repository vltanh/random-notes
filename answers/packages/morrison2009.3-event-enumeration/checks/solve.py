"""Count and index optimal weighted event sets by an ordered-frontier DP."""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction
from graphlib import TopologicalSorter
from pathlib import Path


INITIAL = (0, 0, ())


@dataclass(frozen=True)
class Instance:
    names: tuple
    costs: tuple
    obligations: tuple
    rules: tuple
    precedence: tuple

    @classmethod
    def parse(cls, data):
        names = tuple(row["id"] for row in data["events"])
        indices = {name: index for index, name in enumerate(names)}
        if len(indices) != len(names):
            raise ValueError("Event IDs must be distinct.")
        costs = tuple(Fraction(str(row["cost"])) for row in data["events"])
        if min(costs, default=0) < 0:
            raise ValueError("Event costs must be nonnegative.")
        obligations = []
        for row in data.get("obligations", ()):
            if row["kind"] not in {"exactly_one", "at_least_one"}:
                raise ValueError(f"Unknown obligation type {row['kind']!r}.")
            candidates = frozenset(indices[name] for name in row["events"])
            obligations.append((row["kind"] == "exactly_one", candidates))
        rules = []
        for row in data.get("rules", ()):
            left, right = (indices[name] for name in row["events"])
            kind = row["kind"]
            if kind == "exclude":
                forbidden = (1, 1)
            elif kind == "requires":
                forbidden = (1, 0)
            else:
                raise ValueError(f"Unknown pair rule {kind!r}.")
            rules.append((left, right, *forbidden))
        arcs = tuple(tuple(indices[name] for name in edge)
                     for edge in data.get("precedence", ()))
        return cls(names, costs, tuple(obligations), tuple(rules), arcs)


class FrontierSchedule:
    def __init__(self, instance):
        n = len(instance.names)
        self.rules = [[] for _ in range(n)]
        self.arcs = [[] for _ in range(n)]
        self.event_keep = [0] * n
        self.finish = [0] * n
        self.contribution = [0] * n
        self.exact = 0
        self.reason_infeasible = any(not terms for _, terms in instance.obligations)
        last_use = list(range(n))
        for left, right, first_bit, second_bit in instance.rules:
            earlier, later = sorted((left, right))
            last_use[earlier] = max(last_use[earlier], later)
            if earlier != left:
                first_bit, second_bit = second_bit, first_bit
            self.rules[later].append((earlier, first_bit, second_bit))
        for tail, head in instance.precedence:
            earlier, later = sorted((tail, head))
            last_use[earlier] = max(last_use[earlier], later)
            self.arcs[later].append((tail, head, earlier))
        forget = [0] * n
        for event, last in enumerate(last_use):
            forget[last] |= 1 << event
        active = 0
        for index, dead in enumerate(forget):
            active = (active | (1 << index)) & ~dead
            self.event_keep[index] = active
        for number, (is_exact, candidates) in enumerate(instance.obligations):
            if not candidates:
                continue
            bit = 1 << number
            for event in candidates:
                self.contribution[event] |= bit
            self.finish[max(candidates)] |= bit
            if is_exact:
                self.exact |= bit
        self.uses_precedence = bool(instance.precedence)

    def step(self, i, state, decision):
        live, hits, reach = state
        for earlier, left_bit, right_bit in self.rules[i]:
            other = decision if earlier == i else (live >> earlier) & 1
            if other == left_bit and decision == right_bit:
                return None
        keep = self.event_keep[i]
        if decision:
            new_hits = self.contribution[i]
            if hits & new_hits & self.exact:
                return None
            hits |= new_hits
        closed_atoms = self.finish[i]
        if hits & closed_atoms != closed_atoms:
            return None
        hits &= ~closed_atoms
        if not decision:
            filtered = tuple((event, row & keep) for event, row in reach if keep >> event & 1)
            return (live & keep, hits, filtered)
        if self.uses_precedence:
            closed = dict(reach)
            closed[i] = 0
            for tail, head, earlier in self.arcs[i]:
                if earlier == i or (live >> earlier) & 1:
                    closed[tail] |= 1 << head
            # Earlier transitive paths through deleted vertices are already recorded.
            for middle in closed:
                edge = 1 << middle
                for start in closed:
                    if closed[start] & edge:
                        closed[start] |= closed[middle]
            if any(row >> event & 1 for event, row in closed.items()):
                return None
            reach = tuple((event, row & keep) for event, row in closed.items()
                          if keep >> event & 1)
        return ((live | (1 << i)) & keep, hits, reach)


@dataclass(frozen=True)
class Optimum:
    cost: Fraction
    count: int


class ScenarioTable:
    def __init__(self, instance):
        self.instance = instance
        self.schedule = FrontierSchedule(instance)
        n = len(instance.names)
        self.layers = [{} for _ in range(n + 1)]
        if self.schedule.reason_infeasible:
            return
        reachable = [{INITIAL}]
        for index in range(n):
            targets = set()
            for state in reachable[-1]:
                for target, _ in self.extensions(index, state):
                    targets.add(target)
            reachable.append(targets)
        if INITIAL in reachable[-1]:
            self.layers[n][INITIAL] = Optimum(Fraction(0), 1)
        for index in reversed(range(n)):
            for state in reachable[index]:
                best = None
                for target, decision in self.extensions(index, state):
                    suffix = self.layers[index + 1].get(target)
                    if suffix is None:
                        continue
                    cost = suffix.cost + decision * instance.costs[index]
                    if best is None or cost < best.cost:
                        best = Optimum(cost, suffix.count)
                    elif cost == best.cost:
                        best = Optimum(cost, best.count + suffix.count)
                if best is not None:
                    self.layers[index][state] = best

    def extensions(self, index, state):
        for decision in (0, 1):
            target = self.schedule.step(index, state, decision)
            if target is not None:
                yield target, decision

    @property
    def optimum(self):
        return self.layers[0].get(INITIAL)

    def solutions(self, ranks):
        for rank in ranks:
            yield self.at_rank(rank)

    def at_rank(self, rank):
        if self.optimum is None or not 0 <= rank < self.optimum.count:
            raise IndexError("Rank is outside the range of minimum-cost event sets.")
        state = INITIAL
        chosen = []
        for index, cost in enumerate(self.instance.costs):
            best = self.layers[index][state]
            for target, decision in self.extensions(index, state):
                suffix = self.layers[index + 1].get(target)
                if suffix is None or suffix.cost + decision * cost != best.cost:
                    continue
                if rank < suffix.count:
                    state = target
                    if decision:
                        chosen.append(index)
                    break
                rank -= suffix.count
            else:
                raise AssertionError("The rank must belong to an optimum continuation.")
        return tuple(chosen)

    def order(self, chosen):
        chosen_set = set(chosen)
        predecessors = {i: [] for i in chosen}
        for tail, head in self.instance.precedence:
            if tail in chosen_set and head in chosen_set:
                predecessors[head].append(tail)
        return tuple(TopologicalSorter(predecessors).static_order())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--rank", type=int, default=0)
    parser.add_argument("--limit", type=int, default=1)
    args = parser.parse_args()
    if args.rank < 0 or args.limit < 0:
        parser.error("Use nonnegative values for the rank and limit.")
    instance = Instance.parse(json.loads(args.instance.read_text()))
    table = ScenarioTable(instance)
    answer = table.optimum
    if answer is None:
        print('{"feasible": false}')
        return
    selected = []
    for event_set in table.solutions(range(args.rank, min(args.rank + args.limit, answer.count))):
        selected.append({
            "events": [instance.names[i] for i in event_set],
            "precedence_order": [instance.names[i] for i in table.order(event_set)],
        })
    print(json.dumps({"feasible": True, "cost": str(answer.cost), "count": answer.count,
                      "first_rank": args.rank, "scenarios": selected}, indent=2))


if __name__ == "__main__":
    main()
