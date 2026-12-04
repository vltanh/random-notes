"""Recover a quartet-equivalent level-1 or level-2 bloblet from JSON."""
import argparse
import json
from pathlib import Path

from blob import PAIRINGS, quartet_bit, recover


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("quartets", type=Path)
    cli.add_argument("--level", type=int, choices=(1,2))
    args = cli.parse_args()
    raw = json.loads(args.quartets.read_text())
    taxa = raw["taxa"]
    table = {}
    for q, codes in raw["quartets"]:
        if len(q) != 4 or len(set(q)) != 4 or len(set(codes)) != len(codes):
            cli.error("each quartet row needs four distinct labels and distinct split codes")
        key = tuple(sorted(q))
        if key in table:
            cli.error("repeated quartet")
        mask = 0
        for i in codes:
            if type(i) is not int or not 0 <= i < 3:
                cli.error("split codes must be 0, 1 or 2")
            (a,b), (c,d) = PAIRINGS[i]
            mask |= quartet_bit(q[a],q[b],q[c],q[d])
        table[key] = mask
    try:
        solution = recover(taxa,table,args.level)
    except ValueError as e:
        cli.error(str(e))
    order = solution.order
    print(json.dumps({"order": order, "hybrid_leaves": [order[i] for i in solution.hybrids],
                      "chord_gaps": [[order[i-1],order[i]] for i in solution.chord]}))


if __name__ == "__main__":
    main()
