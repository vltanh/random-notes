"""Read an LCA relation and print the canonical and optional exact repairs."""
import argparse
import json

from repair import canonical_split, conflict_certificate, invalid_leaf_edges, minimum_deletions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    parser.add_argument("--exact", action="store_true")
    args = parser.parse_args()
    with args.instance:
        spec = json.load(args.instance)
    leaves = tuple(spec["leaves"])
    if len(set(leaves)) != len(leaves):
        parser.error("duplicate leaf names")
    arcs = frozenset((tuple(sorted(set(p))), tuple(sorted(set(q)))) for p, q in spec["relation"])
    if any(not p or len(p) > 2 or not set(p) <= set(leaves) for edge in arcs for p in edge):
        parser.error("each label is a singleton or pair on the given leaves")
    forbidden = invalid_leaf_edges(arcs)
    kept, discarded = canonical_split(leaves, arcs - forbidden)
    certificate = conflict_certificate(leaves, arcs)
    result = {"canonical_keep_after_X1_cleanup": sorted(kept),
              "canonical_delete_after_X1_cleanup": sorted(discarded | forbidden),
              "conflict_edge": None if certificate is None else certificate[0],
              "first_conflict": None if certificate is None else sorted(certificate[1])}
    if args.exact:
        optimum, removed = minimum_deletions(leaves, arcs)
        result.update({"optimum_keep": sorted(optimum), "minimum_delete": sorted(removed)})
    print(json.dumps(result, indent=2))
