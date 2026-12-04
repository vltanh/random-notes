"""Check rooted-tree LCA feasibility and print its minimum-height witness."""
import argparse
import json

from thresholds import pair, cluster_tree, minimum_height_distances, saturated_distances


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    parser.add_argument("--height", type=int)
    args = parser.parse_args()
    with args.instance:
        spec = json.load(args.instance)
    leaves = tuple(spec["leaves"])
    index = {x: i for i, x in enumerate(leaves)}
    if len(index) != len(leaves) or not leaves:
        parser.error("leaf names must be distinct and nonempty")

    def label(raw):
        if len(raw) not in (1, 2) or any(x not in index for x in raw):
            parser.error("a label contains one or two given leaf names")
        return pair(index[raw[0]], index[raw[-1]])

    data = [frozenset((label(p), label(q)) for p, q in spec.get(key, []))
            for key in ("R", "S", "comparable")]
    if args.height is None:
        d = minimum_height_distances(len(leaves), *data)
    else:
        d = saturated_distances(len(leaves), args.height, *data)
    result = {"realizable": d is not None}
    if d is not None:
        result.update({"height": max(d.values()), "hierarchy": cluster_tree(leaves, d)})
    print(json.dumps(result, indent=2))
