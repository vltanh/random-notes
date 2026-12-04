"""Replay the committed BROOQS spectral_order function on the binary64 case.

Run with a local copy of circular_seriation.py at the cited Git revision.
The exact certificate in verify.py has no native or numeric dependency.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
from verify import matrix

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("native_file", type=Path)
args = parser.parse_args()
assert sha256(args.native_file.read_bytes()).hexdigest() == "ddf9a41dc1f7b8e42c1c0368bdf56980917b60520e0803d57cc8278ae24518c8"
spec = importlib.util.spec_from_file_location("brooqs_native", args.native_file)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

source = json.loads(Path(__file__).with_name("certificates.json").read_text())[0]
F = matrix(Q(source["gamma"]), [Q(x) for x in source["survivals"]])
result = module.spectral_order(F)
index = result.index(0)
result = result[index:] + result[:index]
result = min(result, result[:1] + result[:0:-1])
print(f"Binary64 returned {result}; exact order is {source['reported_order']}")
