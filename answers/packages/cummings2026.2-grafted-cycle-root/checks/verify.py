"""Exhaustive cycle roots and all tree-edge placements in synthetic attachments."""

from fractions import Fraction
from math import ceil
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from root_edge import RootPlacement, locate_root


def graph(edges):
    out = {}
    for a, b, length in edges:
        out.setdefault(a, []).append((b, length))
        out.setdefault(b, []).append((a, length))
    return out


def distances(tree, start):
    out = {start: 0}
    work = [start]
    while work:
        a = work.pop()
        for b, w in tree.get(a, ()):
            if b not in out:
                out[b] = out[a] + w
                work.append(b)
    return out


def branch(block, random):
    """Generate the unrooted attachment plus its lone anchor vertex -1."""
    active = list(block)
    edges = []
    ancestor = -2
    while len(active) > 1:
        a, b = random.sample(active, 2)
        edges.extend((leaf, ancestor, 2*random.randint(1, 5)) for leaf in (a, b))
        active.remove(a)
        active.remove(b)
        active.append(ancestor)
        ancestor -= 1
    edges.append((-1, active[0], 2*random.randint(1, 5)))
    return edges


def projected_cycle_root(m, panel, root):
    """Suppression from a separate rank along the directed cyclic order."""
    ordered = sorted(((root - v) % m, k) for k, v in enumerate(panel))
    return ordered[0][1] + 4


def standard_blocks(m):
    return tuple((100*v+1,) for v in range(m))


def adaptive_bound(size):
    bound = 0
    while size > 1:
        size = ceil(size/5)
        bound += 1
    return bound


def check_cycle_roots():
    checked = queries = 0
    for m in range(5, 49):
        blocks = standard_blocks(m)
        owner = {b[0]: i for i, b in enumerate(blocks)}
        for root in range(m):
            seen = []
            def decode(taxa):
                seen.append(taxa)
                panel = tuple(owner[x] for x in taxa)
                return projected_cycle_root(m, panel, root), None
            assert locate_root(blocks, decode) == RootPlacement(cycle_edge=(root, (root+1) % m))
            assert len(seen) <= adaptive_bound(m)
            queries += len(seen)
            seen.clear()
            assert locate_root(blocks, decode, adaptive=False) == (
                RootPlacement(cycle_edge=(root, (root+1) % m))
            )
            assert len(seen) == ceil((m-1)/4)
            checked += 1
            queries += len(seen)
    return checked, queries


def check_attachment_roots():
    random = Random(7816)
    checked = queries = 0
    for m in (5, 6, 8, 9, 11, 17, 22):
        for a in range(1, m):
            blocks = list(standard_blocks(m))
            block = tuple(100*a+i for i in range(1, 1+random.randint(1, 12)))
            blocks[a] = block
            owner = {x: i for i, group in enumerate(blocks) for x in group}
            tree_edges = branch(block, random)
            tree = graph(tree_edges)
            distances_to_anchor = distances(tree, -1)
            for edge in tree_edges:
                p, q, length = edge
                rho = -999
                cut_tree = graph(e for e in tree_edges if e != edge)
                far = q if p in distances(cut_tree, -1) else p
                away_side = frozenset(x for x in distances(cut_tree, far) if x in block)
                with_root = graph([e for e in tree_edges if e != edge] +
                                  [(rho, p, length//2), (rho, q, length//2)])
                root_distances = distances(with_root, rho)
                seen = []
                def decode(taxa):
                    seen.append(taxa)
                    panel = tuple(owner[x] for x in taxa)
                    if a not in panel:
                        return projected_cycle_root(m, panel, a), None
                    i = panel.index(a)
                    x = taxa[i]
                    twice_depth = distances_to_anchor[x] + root_distances[-1] - root_distances[x]
                    assert twice_depth > 0 and twice_depth % 2 == 0
                    return i-1, Fraction(1, 2**(twice_depth//2))
                assert locate_root(blocks, decode) == RootPlacement(away_from_cycle=away_side)
                assert len(seen) <= adaptive_bound(m) + len(block)-1
                queries += len(seen)
                seen.clear()
                assert locate_root(blocks, decode, adaptive=False) == RootPlacement(away_from_cycle=away_side)
                assert len(seen) <= ceil((m-1)/4) + len(block)-1
                checked += 1
                queries += len(seen)
    return checked, queries


if __name__ == "__main__":
    cycles, cycle_queries = check_cycle_roots()
    branches, branch_queries = check_attachment_roots()
    print(f"PASS: {cycles} cycle roots and {branches} attachment-edge roots, "
          f"using {cycle_queries + branch_queries} synthetic quintet responses")
