"""Projected split outcomes for rooted binary switching networks."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product
from math import prod


def canonical(side, full):
    return min(side, full ^ side)


def mask(labels, bits):
    result = 0
    for label in labels:
        result |= bits[label]
    return result


def incident(adjacency, start, excluded):
    """Depth-first forest data inside a connected component."""
    order = [start]
    parent = {start: None}
    for u in order:
        for v, edge in adjacency[u]:
            if edge not in excluded and v not in parent:
                parent[v] = u, edge
                order.append(v)
    return order, parent


def find_bridges(adjacency, root):
    order = {root: 0}
    low = order.copy()
    parent = {root: (None, None)}
    stack = [(root, iter(adjacency[root]))]
    bridges = set()
    while stack:
        x, arcs = stack[-1]
        edge = next(arcs, None)
        if edge is None:
            stack.pop()
            previous, back = parent[x]
            if previous is not None:
                low[previous] = min(low[previous], low[x])
                if low[x] > order[previous]:
                    bridges.add(back)
            continue
        y, arc = edge
        if arc == parent[x][1]:
            continue
        if y in order:
            low[x] = min(low[x], order[y])
        else:
            order[y] = low[y] = len(order)
            parent[y] = x, arc
            stack.append((y, iter(adjacency[y])))
    return bridges


def convolve(a, b):
    out = Counter()
    for i, pi in a.items():
        for j, pj in b.items():
            if pi and pj:
                out[i+j] += pi * pj
    return out


class Network:
    def __init__(self, root, arcs, leaves, inheritance=None):
        self.root = root
        self.arcs = tuple(tuple(edge) for edge in arcs)
        if len(set(self.arcs)) != len(self.arcs):
            raise ValueError("duplicate network arcs")
        adjacency, out, incoming = defaultdict(list), defaultdict(list), defaultdict(list)
        for i, (a, b) in enumerate(self.arcs):
            adjacency[a].append((b, i))
            adjacency[b].append((a, i))
            out[a].append(b)
            incoming[b].append(i)

        self.leaves = dict(leaves)
        self.bits = {name: 1 << i for i, name in enumerate(sorted(set(leaves.values())))}
        if set(leaves) - adjacency.keys() or len(self.bits) != len(leaves):
            raise ValueError("leaf nodes and taxon labels must be distinct and valid")
        for v in adjacency:
            degree = len(incoming[v]), len(out[v])
            if v == root:
                valid = ((0, 2),)
            elif v in leaves:
                valid = ((1, 0),)
            else:
                valid = ((1, 2), (2, 1))
            if degree not in valid:
                raise ValueError("expected a rooted binary network with labeled tips")

        remaining = {u: len(incoming[u]) for u in adjacency}
        ready = deque([root])
        reached = 0
        while ready:
            u = ready.popleft()
            reached += 1
            for v in out[u]:
                remaining[v] -= 1
                if not remaining[v]:
                    ready.append(v)
        if reached != len(adjacency):
            raise ValueError("network must be a connected rooted DAG")

        self.full = (1 << len(self.bits)) - 1
        self.adjacency = adjacency
        self.probability = {}
        inherit = inheritance or {}
        reticulations = {u: indices for u, indices in incoming.items() if len(indices) == 2}
        if inherit.keys() - reticulations.keys():
            raise ValueError("inheritance supplied for a non-reticulation")
        for target, indices in reticulations.items():
            given = inherit.get(target, {})
            if given and given.keys() != {self.arcs[i][0] for i in indices}:
                raise ValueError("supply a weight for each reticulation parent")
            for i in indices:
                self.probability[i] = Fraction(given.get(self.arcs[i][0], "1/2"))
            if any(self.probability[i] < 0 for i in indices) or sum(
                    self.probability[i] for i in indices) != 1:
                raise ValueError("reticulation weights must be nonnegative and sum to one")

        self.bridges = find_bridges(adjacency, root)
        self.components = []
        component_of = {}
        for v in adjacency:
            if v in component_of:
                continue
            part, _ = incident(adjacency, v, self.bridges)
            c = len(self.components)
            component_of.update((u, c) for u in part)
            self.components.append(part)

        sides = dict.fromkeys(adjacency, 0)
        for node, name in leaves.items():
            sides[node] = self.bits[name]
        joined = [[] for _ in self.components]
        for i in self.bridges:
            a, b = self.arcs[i]
            j, k = component_of[a], component_of[b]
            joined[j].append((k, i))
            joined[k].append((j, i))

        order, parent = incident(joined, component_of[root], set())
        membership = [0] * len(self.components)
        for c, part in enumerate(self.components):
            membership[c] = sum(sides[v] for v in part)
        bridge_groups = defaultdict(list)
        for c in reversed(order[1:]):
            q, arc = parent[c]
            a, b = self.arcs[arc]
            near, far = (a, b) if component_of[a] == q else (b, a)
            side = membership[c]
            sides[near] |= side
            sides[far] |= self.full ^ side
            membership[q] |= side
            bridge_groups[canonical(side, self.full)].append(arc)
        self.bridge_groups = {group: tuple(sorted(arc_ids)) for group, arc_ids in bridge_groups.items()}

        retics_in = defaultdict(list)
        for indices in reticulations.values():
            block = component_of[self.arcs[indices[0]][1]]
            if any(i in self.bridges for i in indices):
                raise AssertionError("a reticulation arc must belong to a cycle")
            retics_in[block].append(indices)

        self.switches = []
        for block, part in enumerate(self.components):
            local = {u: [(v, e) for v, e in adjacency[u] if e not in self.bridges] for u in part}
            if not any(local.values()):
                continue
            choices = retics_in[block]
            candidates = {edge for pair in choices for edge in pair}
            states = []
            for selected in product(*choices):
                weight = prod(self.probability[i] for i in selected)
                if not weight:
                    continue
                unused = candidates - set(selected)
                traversal, previous = incident(local, part[0], unused)
                if len(traversal) != len(part):
                    raise AssertionError("local switched component is disconnected")
                masks = {u: sides[u] for u in part}
                outcomes = {}
                for u in reversed(traversal[1:]):
                    v, arc = previous[u]
                    outcomes[arc] = canonical(masks[u], self.full)
                    masks[v] |= masks[u]
                states.append((weight, outcomes))
            arcs = sorted({i for arc_list in local.values() for _, i in arc_list})
            self.switches.append((arcs, tuple(states)))

    def ledger(self, coverage, gene_splits):
        observed = set(coverage)
        if len(observed) != len(coverage):
            raise ValueError("coverage must have unique taxon labels")
        present = mask(observed, self.bits)
        projected = set()
        for side in gene_splits:
            labels = set(side)
            if len(labels) != len(side) or not labels or not labels < observed:
                raise ValueError("expected a proper split side on the observed taxa")
            if min(len(side), len(observed)-len(side)) >= 2:
                projected.add(canonical(mask(side, self.bits), present))

        def project(side):
            side = canonical(side & present, present)
            if not side:
                return "structural"
            if min(side.bit_count(), (present ^ side).bit_count()) == 1:
                return "trivial"
            return side

        fixed_rows = [(arc_ids, project(s)) for s, arc_ids in self.bridge_groups.items()]
        fixed = Counter(s for _, s in fixed_rows if isinstance(s, int))
        blocks = []
        ownership = {}
        occupancy = defaultdict(lambda: defaultdict(Counter))
        for b, (arcs, states) in enumerate(self.switches):
            local = []
            for weight, outcomes in states:
                mapped = {i: project(s) for i, s in outcomes.items()}
                visible = Counter(s for s in mapped.values() if isinstance(s, int))
                for s, multiplicity in visible.items():
                    occupancy[s][b][multiplicity] += weight
                    if s not in fixed:
                        owner = ownership.setdefault(s, b)
                        if owner != b:
                            raise AssertionError("an optional split has multiple owning blobs")
                local.append((weight, mapped, visible))
            blocks.append((arcs, local))

        zero_weights = {}
        for s, local in occupancy.items():
            absent = {b: 1-sum(hist.values()) for b, hist in local.items()}
            count_zeros = sum(p == 0 for p in absent.values())
            product_nonzero = prod((p for p in absent.values() if p), start=Fraction(1))
            zero_weights[s] = absent, count_zeros, product_nonzero

        def absence(s, skip=None):
            local, nzeros, nonzero = zero_weights.get(s, ({}, 0, Fraction(1)))
            p = local.get(skip, Fraction(1))
            if nzeros - int(p == 0):
                return Fraction(0)
            return nonzero / (p or 1)

        def update(out, s, weight, own, multiplicity):
            if isinstance(s, str):
                out[s] += weight
                return
            status = "mapped" if s in projected else "discordant"
            unique = absence(s, own) if multiplicity == 1 else Fraction(0)
            out[status] += weight * unique
            out["fused_" + status] += weight * (1 - unique)

        coordinates = []
        for arc_ids, split in fixed_rows:
            outcome = Counter()
            update(outcome, split, Fraction(1), None, fixed[split])
            coordinates.append((arc_ids, outcome))
        for b, (arcs, local) in enumerate(blocks):
            for arc in arcs:
                outcome = Counter()
                for weight, state, visible in local:
                    split = state.get(arc, "inactive")
                    update(outcome, split, weight, b, fixed[split]+visible[split])
                coordinates.append(((arc,), outcome))

        marginals = {}
        for s in fixed.keys() | occupancy.keys():
            distribution = Counter({fixed[s]: Fraction(1)})
            for frequencies in occupancy[s].values():
                frequencies[0] = 1-sum(frequencies.values())
                distribution = convolve(distribution, frequencies)
            marginals[s] = distribution

        base = len(projected) + sum(1-2*int(s in projected) for s in fixed)
        rf = Counter({base: Fraction(1)})
        compatible = Fraction(int(fixed.keys() <= projected and projected <= fixed.keys() | ownership.keys()))
        requirements = defaultdict(set)
        for s in projected & ownership.keys():
            requirements[ownership[s]].add(s)
        for b, (_, local) in enumerate(blocks):
            losses = Counter()
            required = requirements[b]
            matching = Fraction(0)
            for weight, _, visible in local:
                optional = visible.keys() - fixed.keys()
                losses[sum(1 - 2*int(s in projected) for s in optional)] += weight
                if optional == required:
                    matching += weight
            rf = convolve(rf, losses)
            compatible *= matching
        return coordinates, marginals, rf, compatible


def ledger_json(network, coverage, gene_splits):
    coordinates, marginals, rf, compatible = network.ledger(coverage, gene_splits)

    def fractions(distribution):
        return {key: str(value) for key, value in sorted(distribution.items()) if value}

    return {
        "coordinates": [
            {"arcs": [network.arcs[i] for i in arc_ids], "states": fractions(hist)}
            for arc_ids, hist in sorted(coordinates)],
        "split_occupancy": [
            {"side": [name for name, bit in network.bits.items() if bit & split],
             "presence_probability": str(1-history[0]),
             "multiplicity": fractions(history)}
            for split, history in sorted(marginals.items())],
        "rf_distribution": fractions(rf),
        "expected_rf": str(sum(distance * p for distance, p in rf.items())),
        "exact_display_probability": str(compatible),
    }
