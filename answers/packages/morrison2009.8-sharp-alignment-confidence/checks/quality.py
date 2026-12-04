"""Alignment quality against a common distribution of complete alignments."""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


@dataclass(frozen=True)
class Alignment:
    names: tuple[str, ...]
    sequences: tuple[str, ...]
    columns: tuple[tuple[int | None, ...], ...]


def read_fasta(path):
    rows = {}
    name = None
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith(">"):
            name = line[1:].strip()
            if not name or name in rows:
                raise ValueError(f"{path}: empty or duplicate taxon name")
            rows[name] = []
        else:
            if name is None:
                raise ValueError(f"{path}: sequence before first FASTA header")
            rows[name].append(line.upper())
    names = tuple(sorted(rows))
    strings = tuple("".join(rows[name]) for name in names)
    if len(names) < 2 or not strings[0] or len({len(x) for x in strings}) != 1:
        raise ValueError(f"{path}: expected at least two equal-length, nonempty rows")
    if any(not symbol.isalpha() and symbol != "-" for row in strings for symbol in row):
        raise ValueError(f"{path}: only letters and the gap symbol '-' are supported")
    indices = [0] * len(names)
    columns = []
    for aligned in zip(*strings):
        column = []
        for row, symbol in enumerate(aligned):
            column.append(None if symbol == "-" else indices[row])
            indices[row] += int(symbol != "-")
        if all(x is None for x in column):
            raise ValueError(f"{path}: all-gap column")
        columns.append(tuple(column))
    return Alignment(names, tuple(x.replace("-", "") for x in strings), tuple(columns))


def partner_assertions(column):
    """Each source residue has exactly one partner (or no partner) per other row."""
    for r, i in enumerate(column):
        if i is not None:
            for t, j in enumerate(column):
                if r != t:
                    yield r, i, t, j


def column_pairs(column):
    """Canonical unordered homology pairs as (row, index, row, index)."""
    occupied = [(r, i) for r, i in enumerate(column) if i is not None]
    for (r, i), (t, j) in combinations(occupied, 2):
        yield r, i, t, j


def agreement(candidate, posterior):
    """Return exact whole and column scores from weighted reference samples."""
    total = sum(w for w, _ in posterior)
    if any(w < 0 for w, _ in posterior) or total <= 0:
        raise ValueError("Posterior sample weights must be nonnegative with positive sum")
    partners = Counter()
    exact = Counter()
    for w, reference in posterior:
        if (reference.names, reference.sequences) != (candidate.names, candidate.sequences):
            raise ValueError("Candidate and posterior samples must align the same named sequences")
        w = Fraction(w, total)
        for column in reference.columns:
            exact[column] += w
            for claim in partner_assertions(column):
                partners[claim] += w

    result = []
    weighted = Fraction(0)
    assertions = 0
    for col in candidate.columns:
        claims = tuple(partner_assertions(col))
        count = len(claims)
        correct = sum((partners[claim] for claim in claims), Fraction(0))
        weighted += correct
        assertions += count
        result.append({"partner_agreement": correct / count, "exact_column": exact[col],
                       "assertions": count})
    mean_exact = sum((row["exact_column"] for row in result), Fraction(0)) / len(result)
    return {"partner_agreement": weighted / assertions, "mean_exact_column": mean_exact,
            "assertions": assertions, "columns": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path, help="aligned FASTA to evaluate")
    parser.add_argument("samples", type=Path, nargs="+", help="reference/posterior aligned FASTA files")
    parser.add_argument("--weights", nargs="+", type=Fraction, help="one rational weight per reference")
    args = parser.parse_args()
    weights = args.weights or [1] * len(args.samples)
    if len(weights) != len(args.samples):
        parser.error("supply one weight per sample")
    candidate = read_fasta(args.candidate)
    samples = [(weight, read_fasta(path)) for weight, path in zip(weights, args.samples)]
    result = agreement(candidate, samples)
    print(json.dumps(result, indent=2, default=str))


if __name__ == "__main__":
    main()
