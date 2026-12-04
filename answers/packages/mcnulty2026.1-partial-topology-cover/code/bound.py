"""Print exact coalescent bipartition-cover guarantees for a partial topology."""
import argparse
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path

from cover import block_guarantee, edge_model, freeze, leaves, topology_free, worst_refinement


def resolved(tree):
    return isinstance(tree, str) or (len(tree) == 2 and all(resolved(child) for child in tree))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topology", type=Path)
    parser.add_argument("loci", type=int)
    parser.add_argument("--block-size", type=int, help="requires a fully resolved input")
    args = parser.parse_args()
    try:
        data = json.loads(args.topology.read_text(), parse_float=Decimal)
        tree = freeze(data["tree"])
        q = Fraction(data["q_upper"])
        caps = {frozenset(edge["clade"]): edge["q_upper"] for edge in data.get("edge_caps", [])}
        q_for = edge_model(tree, q, caps)
        bound, witness = worst_refinement(tree, q_for, args.loci)
        union, product = topology_free(len(leaves(tree)), q, args.loci)
        result = {
            "loci": args.loci,
            "published_topology_free_union": str(union),
            "topology_free_product": str(product),
            "guaranteed_partial_topology_product": str(bound),
            "minimizing_refinement": witness,
        }
        if args.block_size is not None:
            if not resolved(tree):
                parser.error("--block-size requires a fully resolved species tree")
            result["block_completion_guarantee"] = str(
                block_guarantee(tree, q_for, args.loci, args.block_size))
    except (OSError, KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))
