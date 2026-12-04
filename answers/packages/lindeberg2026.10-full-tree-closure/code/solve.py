"""Read a rooted tree or its promised full order and write a minimum generator."""
import argparse
import json

from generator import minimum_tree_generator, tree_from_full_order


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    args = parser.parse_args()
    with args.instance:
        instance = json.load(args.instance)
    if "tree" in instance:
        tree = instance["tree"]
    else:
        tree = tree_from_full_order(instance["leaves"], instance["full_order"])
    comparisons = sorted(minimum_tree_generator(tree))
    print(json.dumps({"minimum_size": len(comparisons), "comparisons": comparisons}, indent=2))
