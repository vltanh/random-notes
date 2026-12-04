"""Compute the exact LvD height/Type V frontier and one requested schedule."""
import argparse
import json
from pathlib import Path

from frontier import Tree, improvements


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rooted_binary_tree", type=Path)
    parser.add_argument("maximum_height", type=int, help="number of merges on a decomposition path")
    parser.add_argument("--schedule", action="store_true", help="include a best schedule at this cap")
    args = parser.parse_args()
    try:
        tree = Tree(json.loads(args.rooted_binary_tree.read_text()))
        minima = tree.minimum_by_height(args.maximum_height)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    plan = minima[max(minima)]
    output = {
        "species_edges": len(tree.edges),
        "species_height": tree.longest_path(),
        "height_cap": args.maximum_height,
        "height_type_v_frontier": improvements(minima),
        "minimum_type_v_at_cap": None if plan is None else plan.type_v_count,
    }
    if args.schedule and plan is not None:
        output["actual_plan_height"] = plan.height
        output["leaf_vertices"] = tree.leaf_names
        output["schedule"] = tree.schedule(plan)
    print(json.dumps(output, indent=2))
