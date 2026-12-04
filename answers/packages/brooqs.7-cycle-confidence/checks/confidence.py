"""Finite and anytime confidence for a fixed BROOQS component partition.

A quartet is a sorted tuple of four integer labels. A split is encoded by
the position of the smallest label's partner, minus one.
"""
from fractions import Fraction
from collections import defaultdict
from itertools import combinations
from math import comb


def split(q, a, b):
    if q[0] not in (a, b):
        a, b = (label for label in q if label not in (a, b))
    partner = b if a == q[0] else a
    return q.index(partner) - 1


def e_value(wins, losses):
    """Uniform mixture of bets of size between zero and one."""
    total = wins + losses
    term = numerator = 1
    for k in range(1, wins + 1):
        term = term * (total + 2 - k) // k
        numerator += term
    return Fraction(numerator, (total + 1) * comb(total, wins))


class Evidence:
    """Accumulate directed comparisons. A rejected sign remains rejected."""

    def __init__(self, tests, level):
        self.level = Fraction(level)
        if not 0 < self.level < 1:
            raise ValueError("the individual test level must lie in (0,1)")
        self.tests = set(tests)
        self.counts = {q: [0, 0, 0] for q, _, _ in self.tests}
        self.crossed = set()
        self.peak = dict.fromkeys(self.tests, Fraction(1))

    def observe(self, gene_quartets):
        for q, counts in self.counts.items():
            outcome = gene_quartets[q]
            if outcome not in (0, 1, 2):
                raise ValueError(f"quartet {q} must be resolved")
            counts[outcome] += 1

    def checkpoint(self, track_strength=False):
        active = self.tests if track_strength else self.tests - self.crossed
        for test in active:
            q, a, b = test
            n = self.counts[q]
            if n[a] <= n[b]:
                continue
            peak = max(self.peak[test], e_value(n[a], n[b]))
            self.peak[test] = peak
            if peak >= 1 / self.level:
                self.crossed.add(test)
        return self.crossed.copy()

    def conjunction_p(self):
        """Anytime p-value for all tests, when fixed independently of this stream."""
        return max(1 / peak for peak in self.peak.values())


def simultaneous(labels, alpha):
    labels = tuple(sorted(labels))
    if len(labels) < 4 or len(set(labels)) != len(labels):
        raise ValueError("need at least four distinct components")
    tests = {(q, a, b) for q in combinations(labels, 4)
             for a in range(3) for b in range(3) if a != b}
    return Evidence(tests, Fraction(alpha) / len(tests))


def unique_minima(crossed):
    return {(q, b) for q, a, b in crossed
            if all((q, other, b) in crossed for other in range(3) if other != b)}


def permitted(q, a, b, c, d, hybrid, crossed):
    if hybrid in q:
        crossing = split(q, a, c)
        return all((q, crossing, k) not in crossed for k in range(3) if crossing != k)
    major = split(q, a, b)
    minors = [k for k in range(3) if k != major]
    return (all((q, k, major) not in crossed for k in minors)
            and (q, minors[0], minors[1]) not in crossed
            and (q, minors[1], minors[0]) not in crossed)


def canonical(cycle):
    i = cycle.index(min(cycle))
    rotated = cycle[i:] + cycle[:i]
    return min(rotated, rotated[:1] + rotated[:0:-1])


def forced_path(ordinary, hybrid, crossed):
    """Orient forced comparisons and obtain a path if their order is unique."""
    links = defaultdict(set)
    middle_labels = set()
    for triple in combinations(ordinary, 3):
        q = tuple(sorted((hybrid, *triple)))
        allowed = []
        for v in triple:
            crossing = split(q, hybrid, v)
            if all((q, crossing, k) not in crossed for k in range(3) if k != crossing):
                allowed.append(v)
        if not allowed:
            return ()
        if len(allowed) == 1:
            m = allowed[0]
            a, b = (v for v in triple if v != m)
            middle_labels.add(m)
            comparisons = {(a,m), (m,b), (a,b)}
            for group in (comparisons, {(y,x) for x,y in comparisons}):
                for arc in group:
                    links[arc].update(group - {arc})

    ends = set(ordinary) - middle_labels
    if len(ends) < 2:
        return ()
    if len(ends) > 2:
        return None
    left = min(ends)
    known = {(left, v) for v in ordinary if v != left}
    pending = list(known)
    while pending:
        for a,b in links[pending.pop()] - known:
            if (b,a) in known:
                return ()
            known.add((a,b))
            pending.append((a,b))

    remaining = set(ordinary)
    result = []
    while remaining:
        minima = remaining - {b for a,b in known if a in remaining}
        if not minima:
            return ()
        if len(minima) > 1:
            return None
        v = minima.pop()
        result.append(v)
        remaining.remove(v)
    return tuple(result)


def candidates(labels, crossed, limit=None):
    """Generate the compatible confidence set up to cyclic equivalence.

    Limit counts witnesses, rather than dropping unresolved possibilities.
    An absent unique minimum also leaves the species-tree null possible.
    """
    labels = tuple(sorted(labels))
    hybrids = set(labels)
    for q, _ in unique_minima(crossed):
        hybrids.intersection_update(q)
    if limit is not None and limit < 1:
        raise ValueError("limit must be positive")
    emitted = 0
    for hybrid in sorted(hybrids):
        ordinary = tuple(i for i in labels if i != hybrid)
        prescribed = forced_path(ordinary, hybrid, crossed)
        if prescribed is not None:
            if not prescribed:
                continue
            path = (hybrid, *prescribed)
            if all(permitted(tuple(sorted(w)), *w, hybrid, crossed)
                   for w in combinations(path, 4)):
                yield canonical(path), hybrid
                emitted += 1
                if limit is not None and emitted >= limit:
                    return
            continue

        def visit(prefix, remaining):
            if not remaining:
                if prefix[1] < prefix[-1]:
                    yield canonical(prefix), hybrid
                return
            for j, label in enumerate(remaining):
                if all(permitted(tuple(sorted((a,b,c,label))), a,b,c,label, hybrid, crossed)
                       for a,b,c in combinations(prefix, 3)):
                    yield from visit(prefix + (label,), remaining[:j] + remaining[j+1:])

        for witness in visit((hybrid,), ordinary):
            yield witness
            emitted += 1
            if limit is not None and emitted >= limit:
                return


def sparse_tests(proposed_order, proposed_hybrid):
    """Only the tests needed to certify one independently proposed cycle."""
    order = tuple(proposed_order)
    if len(order) < 4 or len(set(order)) != len(order):
        raise ValueError("need at least four distinct components")
    i = order.index(proposed_hybrid)
    others = order[i+1:] + order[:i]
    active = [others[j:j+3] for j in range(len(others)-2)]
    if len(others) >= 4:
        shared = set.intersection(*(set(triple) for triple in active))
        rank = {v: j for j, v in enumerate(others)}
        while shared:
            v = min(shared, key=rank.get)
            triple = tuple(x for x in others if x != v)[:3]
            active.append(triple)
            shared.intersection_update(triple)
    tests = set()
    for a, b, c in active:
        q = tuple(sorted((proposed_hybrid, a, b, c)))
        crossing = split(q, proposed_hybrid, b)
        tests.update((q, k, crossing) for k in range(3) if k != crossing)
    return tests
