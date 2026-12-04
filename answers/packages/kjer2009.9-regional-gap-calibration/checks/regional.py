"""Find shared anchors, calibrate regional gaps, and align via a fixed or best center."""

import argparse
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import hypot, inf, log
from pathlib import Path
from typing import NamedTuple


class Anchor(NamedTuple):
    motif: str
    offsets: tuple[int, ...]


def anchors(rows, width):
    if not rows or width < 1:
        raise ValueError("Expected sequences and a positive anchor width")
    occurrences = []
    for row in rows:
        counts, starts = Counter(), {}
        for i in range(len(row) - width + 1):
            motif = row[i:i+width]
            counts[motif] += 1
            starts[motif] = i
        occurrences.append({motif: starts[motif] for motif, freq in counts.items() if freq == 1})
    shared = set.intersection(*(set(x) for x in occurrences))
    candidates = [Anchor(motif, tuple(x[motif] for x in occurrences)) for motif in shared]
    candidates.sort(key=lambda a: (sum(a.offsets), a.motif))
    scores, previous = [], []
    for i, anchor in enumerate(candidates):
        predecessors = [j for j, other in enumerate(candidates[:i])
                        if all(a + width <= b for a, b in zip(other.offsets, anchor.offsets))]
        best = max(predecessors, key=scores.__getitem__, default=None)
        scores.append(1 if best is None else scores[best] + 1)
        previous.append(best)
    i = max(range(len(scores)), key=scores.__getitem__, default=None)
    chain = []
    while i is not None:
        chain.append(candidates[i])
        i = previous[i]
    return tuple(reversed(chain))


def regions(rows, chain):
    starts = (0,) * len(rows)
    for anchor in chain:
        yield tuple(row[a:b] for row, a, b in zip(rows, starts, anchor.offsets))
        starts = tuple(a + len(anchor.motif) for a in anchor.offsets)
    yield tuple(row[a:] for row, a in zip(rows, starts))


def contrast_sums(lengths):
    """For each row, sum absolute contrasts to the other rows in O(k log k)."""
    total = sum(lengths)
    count = len(lengths)
    below = 0
    sums = [0] * count
    for i, (value, original) in enumerate(sorted((value, j) for j, value in enumerate(lengths))):
        left = value * i - below
        right = total - below - value - value * (count - i - 1)
        sums[original] = left + right
        below += value
    return sums


def estimate_q(mean, q_min=0.03, q_max=0.98):
    if not 0 < q_min <= q_max < 1 or mean < 0:
        raise ValueError("Require nonnegative dispersion and 0 < q_min <= q_max < 1")
    raw = mean / (1 + hypot(1, mean))
    return min(q_max, max(q_min, raw))


def regional_parameters(lengths, q_min=0.03, q_max=0.98):
    if len(lengths) < 2:
        raise ValueError("Expected lengths from at least two rows")
    contrasts = contrast_sums(lengths)
    mean = Fraction(sum(contrasts), len(lengths) * (len(lengths) - 1))
    q = estimate_q(mean, q_min, q_max)
    ordered = sorted(contrasts)
    n = len(ordered)
    p = tuple(Fraction(n - bisect_left(ordered, score), n) for score in contrasts)
    return mean, q, p


class PairResult(NamedTuple):
    cost: float
    left: str
    right: str


def pair_align(left, right, extension, opening, mismatch):
    """Minimize mismatch costs and opening + length * extension over each gap run."""
    n, m = len(left), len(right)
    costs = [[[inf] * 3 for _ in range(m + 1)] for _ in range(n + 1)]
    parent = [[[0] * 3 for _ in range(m + 1)] for _ in range(n + 1)]
    costs[0][0][0] = 0.0
    for i in range(n + 1):
        for j in range(m + 1):
            incoming = []
            if i and j:
                incoming.append((0, i - 1, j - 1, mismatch if left[i-1] != right[j-1] else 0))
            if i:
                incoming.append((1, i - 1, j, extension))
            if j:
                incoming.append((2, i, j - 1, extension))
            for mode, a, b, step in incoming:
                best = min(range(3), key=lambda old: costs[a][b][old]
                           + (opening if mode and old != mode else 0))
                costs[i][j][mode] = costs[a][b][best] + step + (opening if mode and best != mode else 0)
                parent[i][j][mode] = best

    mode = min(range(3), key=costs[n][m].__getitem__)
    score = costs[n][m][mode]
    a, b = [], []
    i, j = n, m
    while i or j:
        old = parent[i][j][mode]
        take_left = mode != 2
        take_right = mode != 1
        a.append(left[i-1] if take_left else "-")
        b.append(right[j-1] if take_right else "-")
        i -= take_left
        j -= take_right
        mode = old
    return PairResult(score, "".join(reversed(a)), "".join(reversed(b)))


def decompose(center, other, n):
    buckets = [""] * (n + 1)
    aligned = []
    j = 0
    for a, b in zip(center, other):
        if a == "-":
            buckets[j] += b
        else:
            aligned.append(b)
            j += 1
    return buckets, aligned


def star_align(rows, extension, opening, mismatch, center=None):
    """An exact optimum for projected center-pair loss, with the center optionally optimized."""
    count = len(rows)
    if center is None:
        pairs = {(i, j): pair_align(rows[i], rows[j], extension, opening, mismatch)
                 for i, j in combinations(range(count), 2)}
        totals = [0.0] * count
        for (i, j), result in pairs.items():
            totals[i] += result.cost
            totals[j] += result.cost
        center = min(range(count), key=totals.__getitem__)
    else:
        pairs = {}

    buckets = []
    chars = []
    center_row = rows[center]
    total = 0.0
    for i, row in enumerate(rows):
        if i == center:
            slot_strings, match = [""] * (len(center_row) + 1), list(center_row)
        else:
            if pairs:
                result = pairs[min(i, center), max(i, center)]
                a, b = (result.left, result.right) if center < i else (result.right, result.left)
            else:
                result = pair_align(center_row, row, extension, opening, mismatch)
                a, b = result.left, result.right
            total += result.cost
            slot_strings, match = decompose(a, b, len(center_row))
        buckets.append(slot_strings)
        chars.append(match)
    widths = [max(map(len, slot)) for slot in zip(*buckets)]
    aligned = []
    for slot, core in zip(buckets, chars):
        out = [value.ljust(width, "-") for value, width in zip(slot, widths)]
        aligned.append("".join(piece + char for piece, char in zip(out[:-1], core)) + out[-1])
    return center, total, tuple(aligned)


def align(rows, width, opening=2.0, mismatch=3.0, center=None, q_min=0.03, q_max=0.98):
    chain = anchors(rows, width)
    alignment = [[] for _ in rows]
    info = []
    for i, pieces in enumerate(regions(rows, chain)):
        lengths = tuple(map(len, pieces))
        dispersion, q, p = regional_parameters(lengths, q_min, q_max)
        extension = -log(q)
        chosen, score, aligned = star_align(pieces, extension, opening, mismatch, center=center)
        for out, block in zip(alignment, aligned):
            out.append(block)
            if i < len(chain):
                out.append(chain[i].motif)
        info.append({"lengths": lengths, "mean_absolute_contrast": str(dispersion), "q": q,
                     "extension": extension, "center": chosen, "score": score,
                     "p_values": [str(val) for val in p]})
    return tuple("".join(parts) for parts in alignment), chain, info


def read_fasta(path):
    records = {}
    name = None
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith(">"):
            name = line[1:].strip()
            if not name or name in records:
                raise ValueError("FASTA headers must be nonempty and unique")
            records[name] = []
        elif name is None:
            raise ValueError("FASTA sequence is missing a header")
        else:
            if not line.isascii() or not line.isalpha():
                raise ValueError("Input FASTA must contain only ungapped ASCII letter sequences")
            records[name].append(line.upper())
    names = tuple(sorted(records))
    rows = tuple("".join(records[name]) for name in names)
    if len(rows) < 2 or any(not row for row in rows):
        raise ValueError("Expected at least two nonempty sequences")
    return names, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="ungapped, homologous FASTA input")
    parser.add_argument("--anchor-width", type=int, required=True)
    parser.add_argument("--alignment", type=Path, required=True, help="output aligned FASTA")
    parser.add_argument("--report", type=Path, required=True, help="output anchors and gap parameters")
    parser.add_argument("--center", help="use this taxon as the center in all regions")
    parser.add_argument("--target", help="a prespecified taxon for length-compatibility testing")
    parser.add_argument("--alpha", type=Fraction, default=Fraction(1, 20))
    parser.add_argument("--opening", type=float, default=2)
    parser.add_argument("--mismatch", type=float, default=3)
    args = parser.parse_args()
    if len({x.resolve() for x in (args.input, args.alignment, args.report)}) < 3:
        parser.error("input, alignment, and report paths must be distinct")
    if not 0 < args.alpha < 1 or not 0 <= args.opening < inf or not 0 <= args.mismatch < inf:
        parser.error("require 0 < alpha < 1 and finite nonnegative costs")
    names, rows = read_fasta(args.input)
    if any(name and name not in names for name in (args.target, args.center)):
        parser.error("target and center must be taxon names from the input")
    center = names.index(args.center) if args.center else None
    aligned, chain, info = align(rows, args.anchor_width, args.opening, args.mismatch, center)
    if args.target:
        target = names.index(args.target)
        threshold = args.alpha / len(info)
        for region in info:
            region["flag_target"] = Fraction(region["p_values"][target]) <= threshold
    args.alignment.write_text("".join(f">{name}\n{row}\n" for name, row in zip(names, aligned)))
    report = {"taxa": names, "anchors": [a._asdict() for a in chain], "regions": info,
              "target": args.target, "alpha": str(args.alpha)}
    args.report.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
