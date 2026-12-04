"""Decide whether the star is a squared tropical Fréchet mean."""
import argparse
import json

from star import nonunique_at_star, star_test, summarize


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    parser.add_argument("--unique", action="store_true",
                        help="check rooted uniqueness when the star is optimal")
    args = parser.parse_args()
    with args.instance:
        spec = json.load(args.instance)
    n = spec["leaves"]
    observations = [summarize(n, item["coordinates"], item.get("weight", 1))
                    for item in spec["observations"]]
    ok, witness, slope = star_test(n, observations)
    result = {"star_is_mean": ok, "descending_partition": witness,
              "descending_half_slope": str(slope) if witness else None}
    if ok and args.unique:
        plateau = nonunique_at_star(n, observations)
        result.update({"star_is_unique_rooted_mean": plateau is None,
                       "flat_partition": plateau})
    print(json.dumps(result, indent=2))
