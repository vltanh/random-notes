"""Solve the common-anchor LCA closure problem via equivalent reachability."""
import argparse
import json
from pathlib import Path

from representative import common_anchor_closure, minimum_common_anchor_arcs


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--maximum-scc", type=int)
    args = parser.parse_args()
    try:
        data = json.loads(args.instance.read_text())
        leaves = data["non_anchor_leaves"]
        anchor = data["anchor_leaf"]
        arcs = [tuple(e) for e in data["arcs"]]
        optimum = minimum_common_anchor_arcs(leaves, arcs, args.maximum_scc)
        closed = common_anchor_closure(anchor, leaves, optimum)
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))

    print(json.dumps({
        "minimum_size": len(optimum),
        "one_minimum_relation": [[[anchor, a], [anchor, b]] for a, b in sorted(optimum)],
        "closure_size": len(closed),
    }, indent=2))
