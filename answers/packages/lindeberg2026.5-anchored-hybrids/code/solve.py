"""Emit the anchored LCA relation and an optimal hybrid-count realization."""
import argparse
import json

from anchored import anchored_network


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    args = parser.parse_args()
    with args.instance:
        spec = json.load(args.instance)
    result = anchored_network(spec["parents"], spec["leaf_rows"])
    print(json.dumps(result, indent=2))
