"""Root-edge reconstruction conditional on a known unicyclic semidirected topology."""

from dataclasses import dataclass


@dataclass(frozen=True)
class RootPlacement:
    """Exactly one of cycle_edge and away_from_cycle is supplied."""

    cycle_edge: tuple[int, int] | None = None
    away_from_cycle: frozenset | None = None


def covering_panels(cycle_size):
    """Each panel contains the hybrid at index zero and four other vertices."""
    if cycle_size < 5:
        raise ValueError("cycle must have at least five vertices")
    for start in range(1, cycle_size, 4):
        current = list(range(start, min(cycle_size, start + 4)))
        current.extend(range(1, 5 - len(current)))
        yield (0, *sorted(current))


def projected_arc(cycle_size, panel, root_index):
    """Half-open cycle-edge interval agreeing with an archive root index 4–8."""
    start = panel[root_index - 4]
    finish = panel[(root_index - 3) % 5]
    return start, finish if finish else cycle_size


def adaptive_panel(lo, hi):
    """Use up to four interior cuts arc-balanced to within one edge."""
    count = hi - lo
    bins = min(5, count)
    chosen = {0, *(lo + (j*count)//bins for j in range(1, bins))}
    for i in range(1, 5):
        if len(chosen) == 5:
            break
        chosen.add(i)
    return tuple(sorted(chosen))


def locate_root(blocks, decode, *, adaptive=True):
    """blocks starts at the hybrid and follows the cycle in either direction.

    decode(panel_taxa) returns (archive_root_index, root_to_cycle_attenuation).
    Only pendant roots (0–3) use the attenuation. Its sixth power works too.
    All probabilities are for exactly five taxa in the supplied order A–E.
    """
    blocks = tuple(tuple(block) for block in blocks)
    m = len(blocks)
    if m < 5 or any(not block for block in blocks):
        raise ValueError("expected at least five nonempty attachment blocks")
    labels = [x for block in blocks for x in block]
    if len(set(labels)) != len(labels):
        raise ValueError("attachment blocks must partition the leaf labels")

    lo, hi = 0, m
    cover = iter(covering_panels(m))
    while True:
        if adaptive:
            if hi - lo == 1:
                break
            panel = adaptive_panel(lo, hi)
        else:
            panel = next(cover, None)
            if panel is None:
                break
        taxa = [blocks[index][0] for index in panel]
        root, attenuation = decode(tuple(taxa))
        if root not in range(9):
            raise ValueError("decoder should report an archive index 0–8")
        if root < 4:
            position = root + 1
            measured = {taxa[position]: attenuation}
            for taxon in blocks[panel[position]][1:]:
                new_taxa = taxa.copy()
                new_taxa[position] = taxon
                next_root, value = decode(tuple(new_taxa))
                if next_root != root:
                    raise ValueError("representatives give inconsistent rooted quintets")
                measured[taxon] = value
            if not all(value is not None and 0 < value < 1 for value in measured.values()):
                raise ValueError("pendant-root attenuation must lie in (0, 1)")
            best = min(measured.values())
            return RootPlacement(away_from_cycle=frozenset(x for x, a in measured.items() if a == best))
        start, stop = projected_arc(m, panel, root)
        lo, hi = max(lo, start), min(hi, stop)
        if lo >= hi:
            raise ValueError("projected root observations are inconsistent")
    if hi - lo != 1:
        raise ValueError("decoded quintets did not identify a unique cycle root edge")
    return RootPlacement(cycle_edge=(lo, (lo + 1) % m))


def exact_decoder(quintet_cf, recover_five_cycle):
    """Use an exact fixed-root image solver such as the cummings2026.4 prototype."""
    def decode(taxa):
        probabilities = tuple(quintet_cf(taxa))
        candidates = {}
        for index in range(9):
            result = recover_five_cycle(index, probabilities)
            if result is not None:
                candidates[index] = result
        if len(candidates) != 1:
            raise ValueError("quintet should have exactly one compatible five-cycle root")
        index, result = next(iter(candidates.items()))
        return index, result["x_1"] if index < 4 else None

    return decode
