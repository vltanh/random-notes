"""Compose real projected CF vectors with a pinned exact five-cycle membership solver."""

from math import prod
from pathlib import Path
import re
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from root_edge import RootPlacement, exact_decoder, locate_root
from verify import projected_cycle_root, standard_blocks

# Nonpendant edges in the order of the archived fiveCycleGraphs.m2 lists.
EDGES = (
    ((-1,1),(1,0),(1,2),(2,3),(3,4),(4,0)),
    ((-1,2),(2,1),(2,3),(1,0),(3,4),(4,0)),
    ((-1,3),(3,4),(3,2),(4,0),(2,1),(1,0)),
    ((-1,4),(4,3),(4,0),(3,2),(2,1),(1,0)),
    ((-1,0),(-1,1),(1,2),(2,3),(3,4),(4,0)),
    ((-1,1),(-1,2),(1,0),(2,3),(3,4),(4,0)),
    ((-1,2),(-1,3),(2,1),(3,4),(4,0),(1,0)),
    ((-1,4),(-1,3),(4,0),(3,2),(2,1),(1,0)),
    ((-1,4),(-1,0),(4,3),(3,2),(2,1),(1,0)),
)


def arc(m, start, stop):
    while start != stop:
        yield start
        start = (start+1) % m


def model_parameters(panel, edge_probabilities, cycle_edge, split, attached):
    """Collapse each unused cycle stretch by the product of its attenuations."""
    m = len(edge_probabilities)
    gaps = dict(zip(range(5), [
        prod(edge_probabilities[e] for e in arc(m, panel[i], panel[(i+1)%5]))
        for i in range(5)
    ]))
    if attached is not None and attached[0] in panel:
        position = panel.index(attached[0])
        model = position-1
        root_edges = {position: attached[1]}
    else:
        if attached is not None:
            cycle_edge = attached[0]
            split = (sp.S.One, edge_probabilities[cycle_edge])
        model = projected_cycle_root(m, panel, cycle_edge)
        position = model-4
        next_pos = (position+1)%5
        root_edges = {
            position: split[0]*prod(edge_probabilities[e]
                                    for e in arc(m, panel[position], cycle_edge)),
            next_pos: split[1]*prod(edge_probabilities[e]
                                    for e in arc(m, (cycle_edge+1)%m, panel[next_pos])),
        }

    params = []
    for start, end in EDGES[model]:
        if start == -1:
            params.append(root_edges[end])
        else:
            index = start if (start+1)%5 == end else end
            params.append(gaps[index])
    # The upstream implementation chooses the smaller-numbered hybrid parent
    # with t_1. Only archive index 8 reverses its cycle side.
    t = sp.Rational(5 if model == 8 else 2, 7)
    return model, dict(zip(sp.symbols("x_1:7") + (sp.Symbol("t_1"),), (*params, t)))


def run(package):
    sys.path.insert(0, str(package / "src"))
    from images import recover
    source = (package / "upstream/fiveCycleParams.m2").read_text()
    x0 = sp.Symbol("x_0")
    maps = {
        int(i): tuple(sp.sympify(x.strip().replace("^", "**")).subs(x0, 1)
                      for x in body.split(",") if x.strip())[1:]
        for i, body in re.findall(r"im(\d+)\s*=\s*\{([^{}]+)\}", source)
    }

    count = 0
    for m in (5, 9, 13):
        base = [sp.Rational(i+4, i+11) for i in range(m)]
        blocks = standard_blocks(m)
        owner = {x: j for j, block in enumerate(blocks) for x in block}
        for root in (0, m//2, m-1):
            split = (sp.Rational(5, 19), sp.Rational(7, 17))
            full = list(base)
            full[root] = split[0]*split[1]

            def vector(taxa):
                panel = tuple(owner[x] for x in taxa)
                j, assignment = model_parameters(panel, full, root, split, None)
                return [p.subs(assignment) for p in maps[j]]

            assert locate_root(blocks, exact_decoder(vector, recover)) == (
                RootPlacement(cycle_edge=(root, (root+1)%m))
            )
            count += 1

    m, attachment = 10, 7
    blocks = list(standard_blocks(m))
    graft = (701,702,703)
    blocks[attachment] = graft
    owner = {x: j for j, block in enumerate(blocks) for x in block}
    base = [sp.Rational(i+4, i+11) for i in range(m)]
    # A binary graft with three nested rootward distances. The root lies
    # on the pendant path to 703, beyond the other branching points.
    depth = {701: 1, 702: 3, 703: 4}

    def vector(taxa):
        panel = tuple(owner[x] for x in taxa)
        attenuation = next((sp.Rational(1, 2**depth[x]) for x in taxa if x in graft), None)
        j, assignment = model_parameters(panel, base, None, None, (attachment, attenuation))
        return [p.subs(assignment) for p in maps[j]]

    assert locate_root(blocks, exact_decoder(vector, recover)) == (
        RootPlacement(away_from_cycle=frozenset({703}))
    )
    print(f"PASS: {count} cycle placements and 1 attachment placement from exact quintet vectors")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
