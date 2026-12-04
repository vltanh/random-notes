"""Read a finite DAG, then report the exact class criterion or a witness."""
import argparse
import json

from matroid import blocked_pair, dag_order, obstruction


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    args = parser.parse_args()
    with args.instance:
        spec = json.load(args.instance)
    leaves, order = dag_order(spec["vertices"], [tuple(e) for e in spec["arcs"]])
    pair = blocked_pair(order)
    result = {"leaves": leaves, "matroid_for_every_realized_relation": pair is None}
    if pair is not None:
        p, q = pair
        equal = (q, p) in order
        first, second = obstruction(p, q, equal)
        result.update({"comparable_labels": pair, "equal_lcas": equal,
                       "ground_relation": sorted(first | second),
                       "minimal_generators": [sorted(first), sorted(second)]})
    print(json.dumps(result, indent=2))
