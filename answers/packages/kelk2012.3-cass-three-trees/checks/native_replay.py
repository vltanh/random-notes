"""Cross-check the example with the optional pinned PhyloCass implementation."""

import json
from pathlib import Path

from phylocass import CassOptions
from phylocass.cass import cass_simple

data = json.loads(Path(__file__).with_name("witness.json").read_text())
clusters = {frozenset(cluster) for cluster in data["clusters"]}
original = clusters | {frozenset({1, 5})}
taxa = [frozenset({i}) for i in range(1, 9)]
options = CassOptions(display_trees=False, time_limit=None, max_networks=None)
assert cass_simple(original, taxa, 3, options) is None
assert cass_simple(clusters, taxa, 3, options) is None
returned = cass_simple(clusters, taxa, 4, options)
assert returned is not None and returned.level() == 4 and returned.represents(clusters)
print("Pinned PhyloCass agrees on the published baseline and the three-tree gap.")
