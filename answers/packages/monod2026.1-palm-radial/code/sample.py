"""Sample tropical radial tree dissimilarities from a JSON specification."""
import argparse
import json

from palm import RootedSampler
from unrooted import UnrootedSampler


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=argparse.FileType("r"))
    args = parser.parse_args()
    with args.instance:
        spec = json.load(args.instance)
    n = spec["leaves"]
    params = {"sigma": spec.get("sigma", 1), "power": spec.get("power", 2)}
    if spec.get("unrooted", False):
        sampler = UnrootedSampler(n, seed=spec.get("seed"),
                                  angular_attempts=spec.get("angular_attempts"), **params)
    else:
        sampler = RootedSampler(n, seed=spec.get("seed"),
                                measure=spec.get("measure", "gap"), **params)
    samples = []
    for _ in range(spec.get("draws", 1)):
        coordinates, attempts = sampler.sample(spec.get("center"), spec.get("max_attempts"))
        samples.append({"dissimilarity_class": coordinates, "radial_proposals": attempts})
    result = {"pair_coordinates": sampler.pairs, "samples": samples}
    if isinstance(sampler, RootedSampler):
        result["log_star_normalizer"] = sampler.log_star_normalizer()
    print(json.dumps(result, indent=2))
