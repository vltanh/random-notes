#!/usr/bin/env python3
"""Independently enumerate literal alignment paths and score projected rows."""

from collections import defaultdict
from itertools import combinations, product
from math import comb, factorial, inf
from random import Random

from update_alignment import solve


def encode(rows):
    seen = defaultdict(int)
    for letters in zip(*rows, strict=True):
        column = set()
        for row, letter in enumerate(letters):
            if letter != '-':
                column.add((row, seen[row]))
                seen[row] += 1
        if column:
            yield frozenset(column)


def assignments(old, new, release, band=None, visit=None):
    frozen = set(range(len(old))) - set(release)
    active = sorted(set(range(len(old) + len(new))) - frozen)
    raw = [s.replace('-', '') for s in (*old, *new)]
    old_columns = tuple(encode(old)) if old else ()
    scaffold = [f for c in old_columns if (f := frozenset(x for x in c if x[0] in frozen))]
    maxima = tuple(len(raw[i]) for i in active)

    def enumerate_from(j, counters, path):
        if band is not None and not band(j, counters):
            return
        if visit is not None:
            visit(j, counters, path)
        if j == len(scaffold) and counters == maxima:
            yield path
            return
        for bits in product((0, 1), repeat=len(active) + 1):
            include, *takes = bits
            if not any(bits) or (include and j == len(scaffold)):
                continue
            after = tuple(i + d for i, d in zip(counters, takes))
            if any(i > limit for i, limit in zip(after, maxima)):
                continue
            column = {(row, idx) for row, idx, take in zip(active, counters, takes) if take}
            if include:
                column.update(scaffold[j])
            yield from enumerate_from(j + include, after, path + (frozenset(column),))

    yield from enumerate_from(0, (0,) * len(active), ())


def literal_score(path, old, new, *, gap_open, gap_extension, mismatch,
                  pair_weights, lost, gained):
    original = tuple(encode(old)) if old else ()
    raw = [s.replace('-', '') for s in (*old, *new)]
    old_matches = {pair for col in original for pair in combinations(sorted(col), 2)}
    matches = {pair for col in path for pair in combinations(sorted(col), 2)
               if pair[1][0] < len(old)}
    cost = len(old_matches - matches) * lost + len(matches - old_matches) * gained
    for i, j in combinations(range(len(raw)), 2):
        projection = []
        for col in path:
            at = dict(col)
            if i in at or j in at:
                projection.append(tuple(raw[row][at[row]] if row in at else '-'
                                        for row in (i, j)))
        weight = pair_weights.get((i, j), 1)
        previous = None
        for x, y in projection:
            if x != '-' and y != '-':
                cost += weight * mismatch * (x != y)
                previous = None
            else:
                direction = 0 if x == '-' else 1
                cost += weight * (gap_extension + gap_open * (direction != previous))
                previous = direction
    return cost, matches


def assert_agreement(old, new, release, settings, band=None):
    result = solve(old, new, release, allowed_prefix=band, **settings)
    costs = [(literal_score(p, old, new, **settings))
             for p in assignments(old, new, release, band=band)]
    assert costs and result.score == min(c for c, _ in costs)
    assert literal_score(tuple(encode(result.alignment)), old, new, **settings)[0] == result.score
    for pair, margins in result.margins.items():
        assert margins == (min((c for c, m in costs if pair in m), default=inf),
                           min((c for c, m in costs if pair not in m), default=inf)), pair
    return len(costs), len(result.margins)


def random_checks():
    rng = Random(519850)
    paths = 0
    margins = 0
    cases = 0
    for _ in range(96):
        old_count = rng.randrange(1, 4)
        width = rng.randrange(1, 4)
        old = tuple(''.join(rng.choice('AC-') for _ in range(width)) for _ in range(old_count))
        new = (''.join(rng.choice('AC') for _ in range(rng.randrange(1, 3))),)
        release = tuple(rng.sample(range(old_count), rng.randrange(0, min(old_count, 2) + 1)))
        settings = dict(gap_open=rng.randrange(4), gap_extension=rng.randrange(1, 4),
                        mismatch=rng.randrange(4), lost=rng.randrange(3), gained=rng.randrange(3),
                        pair_weights={pair: rng.randrange(1, 5)
                                      for pair in combinations(range(old_count + len(new)), 2)})
        options = [None]
        if len(release) == 1 and len(set(old[release[0]])) == 1 and width == len(new[0]):
            options.append(lambda j, x: all(abs(j - i) <= 1 for i in x))
        for band in options:
            visited, certified = assert_agreement(old, new, release, settings, band)
            cases += 1
            paths += visited
            margins += certified
    print(f'{cases} optima, {margins} retain/omit certificates and {paths} paths checked')


def shape_checks():
    def delannoy(r, h):
        return sum(comb(r, j) * comb(h, j) * 2**j for j in range(min(r, h) + 1))

    def stirling(a, h):
        if a == 0:
            return int(h == 0)
        if h == 0:
            return 0
        return h * stirling(a - 1, h) + stirling(a - 1, h - 1)

    checked = 0
    for old, new, release in [(('A-C', '-CC'), ('AC', 'CA'), ()),
                              (('A-C', 'C--', '-CA'), ('C',), (2,)),
                              (('AAC', 'C-C'), ('A', 'C'), (1,)),
                              (('AC',), ('A', 'C'), (0,))]:
        k = len(old) + len(new)
        tables = defaultdict(set)
        frozen = set(range(len(old))) - set(release)
        scaffold = [c for c in encode(old) if any(i in frozen for i, _ in c)]

        def observed(j, counters, path):
            positions = {i: 0 for i in range(k)}
            for t, col in enumerate(path, 1):
                for i, _ in col:
                    positions[i] = t
            rank = {x: p for p, x in enumerate(sorted(set(positions.values())))}
            tables[j, counters].add(tuple(rank[positions[i]] for i in range(k)))

        list(assignments(old, new, release, visit=observed))
        for (j, counters), shapes in tables.items():
            anchors = {}
            for pos, col in enumerate(scaffold[:j], 1):
                for i, _ in col:
                    if i in frozen:
                        anchors[i] = pos
            r = len(set(anchors.values()))
            a = sum(x > 0 for x in counters)
            exact = sum(factorial(h) * stirling(a, h) * delannoy(r, h) for h in range(a + 1))
            assert len(shapes) == exact, (j, counters, r, a, exact, shapes)
            checked += 1
    print(f'{checked} prefix-shape counts matched the exact ordered-partition formula')


def flip_check():
    settings = dict(gap_open=1, gap_extension=1, mismatch=1,
                    pair_weights={(0, 2): 4, (1, 2): 2}, lost=1, gained=1)
    old = ('CA', 'C-')
    pair = ((0, 0), (1, 0))
    before = solve(old, (), (1,), **settings)
    frozen = solve(old, ('A',), (), **settings)
    after = solve(old, ('A',), (1,), **settings)
    assert before.margins[pair] == (2, 5)
    assert frozen.score == 16
    assert after.margins[pair] == (16, 15)
    print('positive stability penalties retained the old match before extension and revised it afterward')
    try:
        solve(old, ('A',), (1,), allowed_prefix=lambda j, v: j == 0 and not any(v), **settings)
    except ValueError as exc:
        assert str(exc) == 'no alignment satisfies the band'
    else:
        raise AssertionError('an infeasible band was accepted')


def bounded_fixture():
    n = 24
    length = 72
    base = 'ACGT' * (length // 4)
    old = tuple(''.join('-' if (i + j) % 6 == 0 else x for j, x in enumerate(base))
                for i in range(n - 1)) + (base,)
    allowed = lambda j, counts: all(abs(j - i) <= 1 for i in counts)
    settings = dict(gap_open=1, gap_extension=1, mismatch=2,
                    pair_weights={}, lost=1, gained=1)
    result = solve(old, (base,), (n - 1,), allowed_prefix=allowed, **settings)
    assert tuple(s.replace('-', '') for s in result.alignment) == tuple(
        s.replace('-', '') for s in old) + (base,)
    frozen_projection = [''.join(col) for col in zip(*result.alignment[:n - 1], strict=True)
                         if any(x != '-' for x in col)]
    assert frozen_projection == [''.join(col) for col in zip(*old[:n - 1], strict=True)]
    assert literal_score(tuple(encode(result.alignment)), old, (base,), **settings)[0] == result.score
    assert len(result.margins) == sum(x != '-' for seq in old[:-1] for x in seq)
    print(f'{n}+1 rows, {length} scaffold columns, {result.states} states and '
          f'{len(result.margins)} old-pair certificates in a width-one band')


if __name__ == '__main__':
    random_checks()
    shape_checks()
    flip_check()
    bounded_fixture()
