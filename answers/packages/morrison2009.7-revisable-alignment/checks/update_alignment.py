"""Exact weighted affine extension with a frozen profile and revisable rows."""

from collections.abc import Iterator
from dataclasses import dataclass
from itertools import combinations
from math import inf

Residue = tuple[int, int]
Homology = tuple[Residue, Residue]
Column = tuple[int | None, ...]
State = tuple[int, tuple[int, ...], tuple[int, ...]]


@dataclass(frozen=True)
class Result:
    score: int
    alignment: tuple[str, ...]
    margins: dict[Homology, tuple[int | float, int | float]]
    states: int


def indexed(rows):
    """Encode letters by their occurrence indices, keeping original column order."""
    offsets = [0] * len(rows)
    columns = []
    if rows:
        for letters in zip(*rows, strict=True):
            emitted = []
            for row, letter in enumerate(letters):
                if letter == '-':
                    emitted.append(None)
                else:
                    emitted.append(offsets[row])
                    offsets[row] += 1
            columns.append(tuple(emitted))
    return columns


def solve(old, new, release, *, gap_open=2, gap_extension=1, mismatch=1,
          pair_weights=None, lost=1, gained=1, allowed_prefix=None):
    """Return a minimum and retain/omit scores for variable old homologies.

    `old` contains equal-length aligned strings and `new` unaligned strings.
    `release` gives zero-based row indices in `old`. A gap of length t costs
    `gap_open + t * gap_extension`, after erasing double-gap columns per pair.
    The optional band is a callable `(scaffold_prefix, counters) -> bool`.
    It specifies the admitted prefix vectors and may exclude every path.
    """
    old = tuple(old)
    new = tuple(new)
    release = frozenset(release)
    if any(i < 0 or i >= len(old) for i in release):
        raise ValueError('released rows must occur in the old alignment')
    if len({len(row) for row in old}) > 1 or any('-' in row for row in new):
        raise ValueError('old rows must share a length and new rows must be ungapped')
    if not old and not new:
        return Result(0, (), {}, 1)
    raw = tuple(row.replace('-', '') for row in old) + new
    row_count = len(raw)
    frozen = tuple(i for i in range(len(old)) if i not in release)
    active = tuple(i for i in range(row_count) if i not in frozen)
    pairs = tuple(combinations(range(row_count), 2))
    varying_pairs = tuple((i, j) for i, j in pairs if i in active or j in active)
    weights = {pair: (pair_weights or {}).get(pair, 1) for pair in pairs}
    original = indexed(old)
    scaffold = tuple(tuple((i, col[i]) for i in frozen if col[i] is not None)
                     for col in original if any(col[i] is not None for i in frozen))
    lengths = tuple(len(raw[i]) for i in active)
    old_homologies = set()
    for col in original:
        for i, j in varying_pairs:
            if j < len(old) and col[i] is not None and col[j] is not None:
                old_homologies.add(((i, col[i]), (j, col[j])))
    by_pivot = {}
    for hypothesis in sorted(old_homologies):
        first, second = hypothesis
        pivot = first if first[0] in active else second
        counterpart = second if pivot == first else first
        by_pivot.setdefault(pivot, []).append((hypothesis, counterpart))

    # Both the frozen pair scores and lost terms on all old hypotheses are
    # constants. Subtract the lost penalty locally whenever a pair is retained.
    constant = lost * len(old_homologies)
    for i, j in pairs:
        if i in active or j in active:
            continue
        last = 0
        for col in original:
            x, y = col[i], col[j]
            if x is None and y is None:
                continue
            if x is not None and y is not None:
                constant += weights[i, j] * mismatch * (raw[i][x] != raw[j][y])
                last = 0
            else:
                direction = 1 if x is not None else -1
                constant += weights[i, j] * (gap_extension + gap_open * (direction != last))
                last = direction

    start = (0, (0,) * len(active), (0,) * row_count)
    end_layer = len(scaffold) + sum(lengths)
    if allowed_prefix is not None and not allowed_prefix(start[0], start[1]):
        raise ValueError('band excludes initial prefix')

    def moves(state: State) -> Iterator[tuple[State, int, Column]]:
        j, counters, ranks = state
        unfinished = sum(1 << a for a, x in enumerate(counters) if x < lengths[a])
        for advance in range(1 + (j < len(scaffold))):
            mask = unfinished
            while mask or advance:
                new_counters = list(counters)
                residues = [None] * row_count
                if advance:
                    for row, pos in scaffold[j]:
                        residues[row] = pos
                for a, row in enumerate(active):
                    if mask & (1 << a):
                        residues[row] = counters[a]
                        new_counters[a] += 1
                next_prefix = j + advance, tuple(new_counters)
                if allowed_prefix is None or allowed_prefix(*next_prefix):
                    cost = 0
                    for i, h in varying_pairs:
                        x, y = residues[i], residues[h]
                        if x is None and y is None:
                            continue
                        if (x is None) != (y is None):
                            continued = ranks[i] > ranks[h] if y is None else ranks[h] > ranks[i]
                            cost += weights[i, h] * (gap_extension + gap_open * (not continued))
                        else:
                            cost += weights[i, h] * mismatch * (raw[i][x] != raw[h][y])
                            if h < len(old):
                                pair = ((i, x), (h, y))
                                cost += -lost if pair in old_homologies else gained
                    newest = row_count
                    stamps = tuple(r if x is None else newest for r, x in zip(ranks, residues))
                    order = {x: p for p, x in enumerate(sorted(set(stamps)))}
                    state_after = (*next_prefix, tuple(order[x] for x in stamps))
                    yield state_after, cost, tuple(residues)
                if not mask:
                    break
                mask = (mask - 1) & unfinished

    layers = [[] for _ in range(end_layer + 1)]
    layers[0].append(start)
    forward = {start: 0}
    previous = {}
    for layer in layers:
        for u in layer:
            for v, charge, column in moves(u):
                if v not in forward:
                    layers[v[0] + sum(v[1])].append(v)
                candidate = forward[u] + charge
                if candidate < forward.get(v, inf):
                    forward[v] = candidate
                    previous[v] = u, column
    if not layers[-1]:
        raise ValueError('no alignment satisfies the band')
    finish = min(layers[-1], key=forward.__getitem__)
    traceback = []
    cursor = finish
    while cursor in previous:
        cursor, column = previous[cursor]
        traceback.append(column)
    alignment = tuple(''.join('-' if col[i] is None else raw[i][col[i]]
                              for col in reversed(traceback)) for i in range(row_count))

    backward = dict.fromkeys(layers[-1], 0)
    margins = {hypothesis: [inf, inf] for hypothesis in old_homologies}
    for layer in reversed(layers[:-1]):
        for u in layer:
            best = inf
            for v, charge, column in moves(u):
                suffix = backward.get(v, inf)
                if suffix == inf:
                    continue
                best = min(best, charge + suffix)
                total = forward[u] + charge + suffix + constant
                for row in active:
                    pos = column[row]
                    if pos is None:
                        continue
                    for hypothesis, (target_row, target_pos) in by_pivot.get((row, pos), ()):
                        kind = int(column[target_row] != target_pos)
                        margins[hypothesis][kind] = min(margins[hypothesis][kind], total)
            if best != inf:
                backward[u] = best
    return Result(forward[finish] + constant, alignment,
                  {key: tuple(values) for key, values in sorted(margins.items())}, len(forward))
