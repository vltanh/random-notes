"""Compute a SplitAligner-style projected network ledger from JSON."""

import argparse
import json
from pathlib import Path

from network import Network, ledger_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", type=Path, help="JSON network with arcs and leaf labels")
    parser.add_argument("gene", type=Path, help="JSON observed taxa and split sides")
    args = parser.parse_args()
    try:
        network = Network(**json.loads(args.network.read_text()))
        gene = json.loads(args.gene.read_text())
        outcome = ledger_json(network, gene["taxa"], gene["splits"])
    except (OSError, KeyError, ValueError, TypeError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(outcome, indent=2))


if __name__ == "__main__":
    main()
