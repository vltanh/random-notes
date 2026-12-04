"""Identify Reg2 from a complete sparse LCA comparison relation."""
import argparse
import json
from pathlib import Path

from regularization import Observation


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("observation", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.observation.read_text())
        result = Observation(data["leaves"], data["comparisons"]).analyze()
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))
